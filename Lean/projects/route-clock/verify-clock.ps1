$version="4.36.0"; $modules="RouteWitness","Four","Upper","Cube","Inheritance","FourPrime"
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
