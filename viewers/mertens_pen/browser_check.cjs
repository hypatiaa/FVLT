// browser_check.cjs: opens the viewer from disk in headless Chromium, drives the controls, saves screenshots.
// Usage: node browser_check.cjs   (needs the playwright package already installed under s6_atom/node_modules)
const path = require("path");
const { chromium } = require(path.join(__dirname, "..", "node_modules", "playwright"));
(async () => {
  const url = "file:///" + path.join(__dirname, (process.argv[2] || "mertens_pen_viewer_v0_2.html")).replace(/\\/g, "/");
  const browser = await chromium.launch();
  const errors = [];
  let fail = 0;
  const check = (ok, msg) => { console.log((ok ? "ok   " : "FAIL ") + msg); if (!ok) fail++; };
  for (const [name, vp] of [["phone", { width: 390, height: 844 }], ["desktop", { width: 1280, height: 900 }]]) {
    const ctx = await browser.newContext({ viewport: vp, deviceScaleFactor: 2, hasTouch: name === "phone" });
    const page = await ctx.newPage();
    page.on("pageerror", e => errors.push(name + ": " + e.message));
    page.on("console", m => { if (m.type() === "error") errors.push(name + " console: " + m.text()); });
    await page.goto(url);
    await page.waitForTimeout(200);
    check(await page.evaluate(() => window.__mertens.T.N === 30 && window.__mertens.k === 30), name + " starts at N = 30, rung 30");
    check((await page.textContent("#r_M")).trim() === "−3", name + " M(30) reads -3");
    check((await page.textContent("#r_L")).trim() === "2,329,089,562,800", name + " lcm(1..30) readout");
    check(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth), name + " no sideways scroll");
    await page.screenshot({ path: path.join(__dirname, "shot_" + name + "_N30.png"), fullPage: name === "phone" });
    // step down one rung: rung 29 is prime
    await page.click("#prev");
    check((await page.textContent("#r_c")).includes("29") && (await page.textContent("#r_c")).includes("prime"), name + " rung 29 marked prime");
    check((await page.textContent("#r_ag")).trim() === "yes" && (await page.textContent("#r_mu")).trim() === "−1", name + " rung 29: add = multiply = -1");
    // tower height 100, pen follows to the top
    await page.evaluate(() => { const n = document.getElementById("n"); n.value = 30; });
    await page.click("#next");
    await page.evaluate(() => { const n = document.getElementById("n"); n.value = 100; n.dispatchEvent(new Event("input")); });
    check(await page.evaluate(() => window.__mertens.T.N === 100 && window.__mertens.k === 100), name + " N = 100, pen at 100");
    check((await page.textContent("#r_M")).trim() === "+1", name + " M(100) reads +1");
    // drag turns the view
    const yaw0 = await page.evaluate(() => window.__mertens.view.yaw);
    const box = await page.locator("#cv").boundingBox();
    await page.mouse.move(box.x + box.width / 2, box.y + box.height / 2);
    await page.mouse.down(); await page.mouse.move(box.x + box.width / 2 + 80, box.y + box.height / 2 + 20, { steps: 5 }); await page.mouse.up();
    check(await page.evaluate(y => window.__mertens.view.yaw !== y, yaw0), name + " drag turns the tower");
    await page.screenshot({ path: path.join(__dirname, "shot_" + name + "_N100_turned.png") });
    await page.click("#reset");
    check(await page.evaluate(y => Math.abs(window.__mertens.view.yaw - y) < 1e-12, yaw0), name + " reset restores the view");
    // fixed views
    await page.evaluate(() => { const n = document.getElementById("n"); n.value = 146; n.dispatchEvent(new Event("input")); });
    for (const [btn, yaw, pitch, word] of [["#vSide", -Math.PI / 2, 0, "side"], ["#vTop", 0, Math.PI / 2, "top down"], ["#vFront", 0, 0, "front"]]) {
      await page.click(btn);
      const v = await page.evaluate(() => ({ yaw: window.__mertens.view.yaw, pitch: window.__mertens.view.pitch, name: window.__mertens.viewName() }));
      check(Math.abs(v.yaw - yaw) < 1e-12 && Math.abs(v.pitch - pitch) < 1e-12 && v.name.startsWith(word), name + " view button " + btn + " -> " + v.name.split(":")[0]);
      await page.screenshot({ path: path.join(__dirname, "shot_" + name + "_N146_" + word.replace(" ", "") + ".png") });
    }
    // a drag from a fixed view makes it free; pitch stays within a quarter turn
    await page.mouse.move(box.x + box.width / 2, box.y + box.height / 2);
    await page.mouse.down(); await page.mouse.move(box.x + box.width / 2 + 30, box.y + box.height / 2 + 900, { steps: 6 }); await page.mouse.up();
    check(await page.evaluate(() => window.__mertens.viewName() === "free" && Math.abs(window.__mertens.view.pitch) <= Math.PI / 2 + 1e-12), name + " drag gives a free view, pitch clamped");
    await page.click("#reset");
    check(await page.evaluate(() => window.__mertens.viewName().startsWith("tower") && window.__mertens.view.zoom === 1), name + " Tower restores the oblique view");
    // play from the start advances the pen
    await page.evaluate(() => window.__mertens.setK(0));
    check((await page.textContent("#r_c")).includes("start"), name + " rung 0 reads start");
    await page.click("#play"); await page.waitForTimeout(1200); await page.click("#play");
    const kk = await page.evaluate(() => window.__mertens.k);
    check(kk >= 2 && kk <= 6, name + " play advanced the pen to rung " + kk);
    // canvas is not blank and has a white background
    const px = await page.evaluate(() => { const c = document.getElementById("cv"), d = c.getContext("2d").getImageData(0, 0, c.width, c.height).data; let non = 0; for (let i = 0; i < d.length; i += 4) if (d[i] < 250 || d[i + 1] < 250 || d[i + 2] < 250) non++; return { non, corner: [d[0], d[1], d[2]] }; });
    check(px.non > 500 && px.corner.join() === "255,255,255", name + " canvas drawn on white (" + px.non + " inked pixels)");
    await ctx.close();
  }
  check(errors.length === 0, "no page errors" + (errors.length ? ": " + errors.join(" | ") : ""));
  await browser.close();
  console.log(fail ? "RESULT: " + fail + " failed" : "RESULT: all passed");
  process.exit(fail ? 1 : 0);
})();
