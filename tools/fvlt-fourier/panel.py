"""Loopback-only Fourier transfer panel; serve the same handler as the MCP tool."""
import json
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlsplit

from mcp_server import MAX_LINE_BYTES, TOOLS, load_json, validate_arguments
from transfer import conductor_transfer
from alpoge_example import alpoge_example
from garcia_torus import garcia_phase_torus
from dual_fock import dual_fock_crt
from gram_pairing import gram_pairing
from padic_cartan import padic_cartan_coset_probe

PAGE = Path(__file__).with_name("conductor_transfer.html")
GENESIS_FILES = (
    "genesis-garcia-.html", "genesis-garcia_sums.html", "genesis-garcia-2_per-orbit.html",
    "genesis-ramanujan.html", "genesis_fourier_paths_v0_1.html",
    "genesis_fourier_paths_v0_2.html", "menagerie.html", "garcia_phasors.js", "gaussian_figures.js",
)
ENDPOINTS = {"/garcia-torus": ("GarciaPhaseTorus", garcia_phase_torus),
             "/transfer": ("ConductorTransfer", conductor_transfer),
             "/character-projection": ("AlpogeCharacterProjection", alpoge_example),
             "/dual-fock": ("DualFockCRT", dual_fock_crt),
             "/gram-pairing": ("GramPairing", gram_pairing),
             "/padic-cartan": ("PadicCartanCosetProbe", padic_cartan_coset_probe)}


class PanelHandler(BaseHTTPRequestHandler):
    def respond(self, code, data, mime):
        self.send_response(code)
        self.send_header("Content-Type", mime)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.end_headers()
        self.wfile.write(data)

    def local_request(self):
        port = self.server.server_port
        host = self.headers.get("Host")
        return (host in {f"127.0.0.1:{port}", f"localhost:{port}"} and
                self.headers.get("Origin") in {None, f"http://{host}"})

    def do_GET(self):
        pages = {"/garcia_torus.html": PAGE.with_name("garcia_torus.html"),
                 "/": PAGE, "/conductor_transfer.html": PAGE,
                 "/gram_pairing.html": PAGE.with_name("gram_pairing.html"),
                 "/padic_cartan.html": PAGE.with_name("padic_cartan.html")}
        for name in GENESIS_FILES:
            pages["/genesis/" + name] = PAGE.parent / "genesis" / name
        path = urlsplit(self.path).path
        if not self.local_request() or path not in pages:
            return self.send_error(404)
        mime = "text/javascript" if path.endswith(".js") else "text/html"
        self.respond(200, pages[path].read_bytes(), mime + "; charset=utf-8")

    def do_POST(self):
        if not self.local_request() or self.path not in ENDPOINTS:
            return self.send_error(404)
        if self.headers.get_content_type() != "application/json":
            return self.send_error(415)
        try:
            size = int(self.headers.get("Content-Length", "0"))
            if not 0 < size <= MAX_LINE_BYTES:
                return self.send_error(413)
            args = load_json(self.rfile.read(size).decode("utf-8"))
            if not isinstance(args, dict):
                raise ValueError("Expected a JSON request object")
            name, handler = ENDPOINTS[self.path]
            validate_arguments(next(spec for spec in TOOLS if spec["name"] == name), args)
            data = handler(**args)
        except (ValueError, RecursionError) as error:
            msg = {"error": getattr(error, "code", "INVALID_ARGUMENT"), "message": str(error)}
            return self.respond(400, json.dumps(msg).encode(), "application/json")
        self.respond(200, json.dumps(data).encode(), "application/json")


def serve(port=0):
    with ThreadingHTTPServer(("127.0.0.1", port), PanelHandler) as server:
        print(f"Conductor transfer panel at http://127.0.0.1:{server.server_port}/", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    serve()
