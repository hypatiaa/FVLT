$version="4.35.0"; $modules="Walker","Certificate","Returns","Rule30Encoding","Rule30Generate","Rule30Regression"
$ErrorActionPreference='Stop'
$env:LEAN_PATH=(Get-Location).Path
$bin="$HOME/.elan/toolchains/leanprover--lean4---v$version/bin"
& "$bin/lean.exe" --version
foreach($n in $modules){
  Write-Output "$n $((Get-FileHash "$n.lean").Hash)"
  & "$bin/lean.exe" -j2 -t0 -DwarningAsError=true -o "$n.olean" "$n.lean"
  if($LASTEXITCODE){throw $n}
  & "$bin/leanchecker.exe" $n
  if($LASTEXITCODE){throw $n}
  Write-Output "kernel replay PASS $n"
}
