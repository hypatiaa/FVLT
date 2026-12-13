"""Configuration tests. Only temporary directories are used."""
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from ruamel.yaml import YAML
import install


class ProfileTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="Hermes test ")
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name)
        self.cfg = self.home / "config.yaml"
        self.original = (b"# retain this comment\r\nmcp_servers:\r\n  other: {command: test}\r\n"
                         b"skills:\r\n  external_dirs: [existing]\r\n"
                         b"platform_toolsets: {cli: [other]}\r\nmodel: 'example'\r\n")
        self.cfg.write_bytes(self.original)
        stub = patch.object(install, "stdio")
        self.smoke = stub.start()
        self.addCleanup(stub.stop)

    def test_round_trip(self):
        install.edit(self.home)
        result = self.cfg.read_bytes()
        data = YAML(typ="safe").load(result)
        self.assertEqual(data["mcp_servers"]["other"], {"command": "test"})
        self.assertEqual(data["platform_toolsets"], {"cli": ["other"]})
        self.assertEqual(data["skills"]["external_dirs"][0], "existing")
        self.assertEqual(data["mcp_servers"][install.KEY], install.settings()["mcp_servers"][install.KEY])
        self.assertIn(b"# retain this comment\r\n", result)
        install.edit(self.home)
        self.assertEqual(result, self.cfg.read_bytes())
        self.smoke.assert_called_once_with(False)
        install.edit(self.home, undo=True)
        self.assertEqual(self.cfg.read_bytes(), self.original)
        self.assertEqual(list(self.home.iterdir()), [self.cfg])

    def test_blank(self):
        self.cfg.write_bytes(b"")
        install.edit(self.home)
        install.edit(self.home, undo=True)
        self.assertEqual(self.cfg.read_bytes(), b"")

    def test_conflict(self):
        for old in (b"mcp_servers: {fvlt-fourier: {command: custom}}",
                    b"skills: {external_dirs: wrong}", b"skills: false",
                    b"other: &shared {}\nmcp_servers: *shared\n"):
            with self.subTest(old=old):
                self.cfg.write_bytes(old)
                with self.assertRaises(RuntimeError):
                    install.edit(self.home)
                self.assertEqual(self.cfg.read_bytes(), old)

    def test_failed_check(self):
        self.smoke.side_effect = RuntimeError("failed check")
        with self.assertRaises(RuntimeError):
            install.edit(self.home)
        self.assertEqual(self.cfg.read_bytes(), self.original)
        self.assertEqual(list(self.home.iterdir()), [self.cfg])

    def test_later_changes(self):
        install.edit(self.home)
        modified = self.cfg.read_bytes() + b"\n# change\n"
        self.cfg.write_bytes(modified)
        with self.assertRaises(RuntimeError):
            install.edit(self.home, undo=True)
        self.assertEqual(self.cfg.read_bytes(), modified)

    def test_damaged_backup(self):
        install.edit(self.home)
        before = self.cfg.read_bytes()
        (self.home / ".fvlt-config.backup").write_bytes(b"truncated")
        with self.assertRaises(RuntimeError):
            install.edit(self.home, undo=True)
        self.assertEqual(self.cfg.read_bytes(), before)


if __name__ == "__main__":
    unittest.main()
