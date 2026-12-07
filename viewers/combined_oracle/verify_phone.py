"""Replay phone gestures on the combined oracle with Chromium's real touch pipeline."""
import math
import sys
from pathlib import Path
from playwright.sync_api import sync_playwright

url = sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name("index.html").as_uri()
with sync_playwright() as pw:
    browser = pw.chromium.launch(channel="chrome", headless=True)
    ctx = browser.new_context(**pw.devices["iPhone 13"])
    page = ctx.new_page()
    errors = []
    page.on("pageerror", lambda error: errors.append(str(error)))
    page.goto(url)
    speeds=page.get_by_role("group",name="Playback speed")
    assert speeds.get_by_role("radio",name="½×").is_checked()
    speeds.get_by_text("⅛×",exact=True).tap()
    page.locator("#penPlay").tap()
    page.wait_for_function("Number(document.querySelector('#penClock').value)>0")
    t=page.locator("#penClock").input_value()
    speeds.get_by_text("¼×",exact=True).tap()
    assert speeds.get_by_role("radio",name="¼×").is_checked()
    assert page.locator("#penPlay").get_attribute("aria-pressed")=="true"
    assert float(page.locator("#penClock").input_value())>=float(t)
    page.locator("#penReset").tap()
    assert speeds.get_by_role("radio",name="¼×").is_checked()
    print("PASS touch playback speed, slower default, live rate change")
    cdp = ctx.new_cdp_session(page)
    def touch(event, *points):
        cdp.send("Input.dispatchTouchEvent", {"type":event, "touchPoints":[
            {"x":x, "y":y,"id":i} for i,x,y in points]})
        page.evaluate("() => new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(r)))")
    for i, selector in enumerate(["#penFlat","#penTorus","#penHopf"]):
        canvas = page.locator(selector)
        canvas.evaluate("e=>e.scrollIntoView({block:'center',behavior:'instant'})")
        box = canvas.bounding_box()
        x,y = (box["x"]+box["width"]/2,box["y"]+box["height"]/2)
        scroll = page.evaluate("scrollY")
        camera = lambda: page.evaluate("i=>({...cameras[i]})",i)
        pixel = lambda: canvas.evaluate("c=>c.toDataURL()")
        start, picture = camera(),pixel()
        touch("touchStart",(1,x,y))
        touch("touchMove",(1,x+30,y+12))
        touch("touchEnd")
        rot = camera()
        assert rot["yaw"]!=start["yaw"] and rot["x"]==0 and picture!=pixel(), (
            start,rot,box,page.evaluate("([x,y])=>[innerWidth,innerHeight,document.elementFromPoint(x,y)?.tagName,visualViewport.scale,document.documentElement.scrollWidth]",[x,y]),errors)
        if i: assert rot["pitch"]!=start["pitch"]
        touch("touchStart",(1,x-24,y),(2,x+24,y))
        touch("touchMove",(1,x-4,y+15),(2,x+44,y+15))
        pan = camera()
        assert math.isclose(pan["zoom"],1,abs_tol=.001) and pan["yaw"]==rot["yaw"], (pan,rot)
        assert math.isclose(pan["x"],20*520/box["width"],abs_tol=1)
        assert math.isclose(pan["y"],15*410/box["height"],abs_tol=1)
        touch("touchMove",(1,x-28,y+15),(2,x+68,y+15))
        zoom = camera()
        assert math.isclose(zoom["zoom"],2,abs_tol=.02)
        assert math.isclose(zoom["x"],pan["x"],abs_tol=1)
        assert math.isclose(zoom["y"],pan["y"],abs_tol=1)
        touch("touchCancel")
        assert page.evaluate("scrollY")==scroll
        touch("touchStart",(3,x,y))
        touch("touchMove",(3,x+16,y))
        touch("touchEnd")
        assert camera()["yaw"]!=zoom["yaw"] and camera()["zoom"]==zoom["zoom"]
        canvas.locator("..").get_by_role("button",name="Reset view").click()
        assert camera()==start
        print("PASS",selector,"rotation, pan, anchored pinch, cancel/restart, reset",flush=True)
    assert not page.locator("#cameraDrag").is_visible()
    # A mouse preference already set on a hybrid device must not change touch.
    page.locator("#cameraDrag").evaluate("s=>s.value='pan'")
    canvas.evaluate("e=>e.scrollIntoView({block:'center',behavior:'instant'})")
    box=canvas.bounding_box()
    x,y=box["x"]+60,box["y"]+85
    touch("touchStart",(1,x,y))
    touch("touchMove",(1,x+24,y+12))
    touch("touchEnd")
    assert camera()["yaw"]!=start["yaw"] and camera()["x"]==0
    scroll=page.evaluate("scrollY")
    touch("touchStart",(1,4,450))
    touch("touchMove",(1,4,350))
    touch("touchMove",(1,4,270))
    touch("touchEnd")
    page.wait_for_function("s=>scrollY>s",arg=scroll,timeout=3000)
    assert not errors,errors
    print("PASS touch independent of mouse preference; scrolling outside canvas")
    desktop = browser.new_page(viewport={"width":1280,"height":800})
    desktop.on("pageerror", lambda error: errors.append(str(error)))
    desktop.goto(url)
    pref = desktop.locator("#cameraDrag")
    assert pref.is_visible() and pref.input_value()=="rotate"
    for i,selector in enumerate(["#penFlat","#penTorus","#penHopf"]):
        canvas = desktop.locator(selector)
        canvas.evaluate("e=>e.scrollIntoView({block:'center',behavior:'instant'})")
        box = canvas.bounding_box()
        x,y = box["x"]+box["width"]/2,box["y"]+box["height"]/2
        def mouse_drag(button):
            desktop.mouse.move(x,y)
            desktop.mouse.down(button=button)
            desktop.mouse.move(x+24,y+12,steps=3)
            desktop.mouse.up(button=button)
        def pose():
            return desktop.evaluate("i=>({...cameras[i]})",i)
        initial = pose()
        mouse_drag("left")
        rotated = pose()
        assert rotated["yaw"]!=initial["yaw"] and rotated["x"]==initial["x"]
        mouse_drag("right")
        panned = pose()
        assert panned["yaw"]==rotated["yaw"] and panned["x"]>rotated["x"]
        assert canvas.evaluate("e=>!e.dispatchEvent(new MouseEvent('contextmenu',{cancelable:true}))")
    pref.select_option("pan")
    canvas.evaluate("e=>e.scrollIntoView({block:'center',behavior:'instant'})")
    box = canvas.bounding_box()
    x,y = box["x"]+box["width"]/2,box["y"]+box["height"]/2
    before = pose()
    mouse_drag("left")
    assert pose()["x"]>before["x"] and pose()["yaw"]==before["yaw"]
    desktop.keyboard.down("Shift")
    mouse_drag("left")
    desktop.keyboard.up("Shift")
    assert pose()["yaw"]!=before["yaw"]
    assert not errors,errors
    print("PASS mouse left/right drag on all views, one-button override and Shift")
    browser.close()
