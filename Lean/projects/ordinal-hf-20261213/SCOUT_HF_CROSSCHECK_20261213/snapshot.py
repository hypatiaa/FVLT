"""Read-only source capture. Does not transfer build outputs."""
import hashlib, io, pathlib, subprocess, tarfile
p=pathlib.Path(__file__).resolve().parent
remote='/home/saphir/prime-hierarchy-extension-20261213'
ssh=['ssh','-o','BatchMode=yes','-o','StrictHostKeyChecking=yes','scout']
files='FVLT/*.lean Audit*.lean SHA256SUMS verify*.sh EXTENSION.md'
def manifest():
    return subprocess.check_output(ssh+[f'cd {remote} && sha256sum {files}'])
before=manifest()
snap=subprocess.check_output(ssh+[f'cd {remote} && tar cf - {files}'])
after=manifest()
assert before==after, 'concurrent changes while snapshotting'
out=p/'source'
out.mkdir(exist_ok=False)
with tarfile.open(fileobj=io.BytesIO(snap)) as t:
    for f in t:
        assert f.isfile() and not pathlib.PurePosixPath(f.name).is_absolute() and '..' not in f.name and '\\' not in f.name and ':' not in f.name
        buf=t.extractfile(f).read()
        assert f'{hashlib.sha256(buf).hexdigest()}  {f.name}'.encode() in before.splitlines()
        dst=out/f.name
        dst.parent.mkdir(parents=True,exist_ok=True)
        dst.write_bytes(buf)
(p/'SCOUT_SOURCE_SHA256').write_bytes(before)
print('Verified',len(before.splitlines()),'source files including',len(list((out/'FVLT').glob('*.lean'))),'Lean modules')
