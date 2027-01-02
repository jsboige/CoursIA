"""Sert ce dossier sur 127.0.0.1, avec les types MIME qu'attendent les modules JavaScript."""
from __future__ import annotations

import functools
import http.server
import pathlib
import sys
import threading

ICI = pathlib.Path(__file__).resolve().parent
MOTEUR = ICI / "node_modules" / "@alpaca-software" / "web-flora" / "dist"


class Service(http.server.SimpleHTTPRequestHandler):
    extensions_map = {**http.server.SimpleHTTPRequestHandler.extensions_map,
                      ".js": "text/javascript", ".html": "text/html; charset=utf-8"}

    def end_headers(self) -> None:
        self.send_header("Cache-Control", "no-store")
        super().end_headers()

    def log_message(self, *args: object) -> None:
        pass


def ouvrir(port: int = 0) -> http.server.ThreadingHTTPServer:
    if not MOTEUR.exists():
        sys.exit(f"moteur absent : npm install --ignore-scripts --prefix {ICI.as_posix()}")
    return http.server.ThreadingHTTPServer(("127.0.0.1", port), functools.partial(Service, directory=str(ICI)))


def en_fond(port: int = 0) -> tuple[http.server.ThreadingHTTPServer, str]:
    service = ouvrir(port)
    threading.Thread(target=service.serve_forever, daemon=True).start()
    return service, f"http://127.0.0.1:{service.server_address[1]}"


if __name__ == "__main__":
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 8899
    print(f"http://127.0.0.1:{port}/essai/", flush=True)
    ouvrir(port).serve_forever()
