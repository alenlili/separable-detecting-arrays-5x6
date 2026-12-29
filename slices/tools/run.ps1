$ErrorActionPreference='Stop'
$proc = [System.Diagnostics.Process]::GetCurrentProcess()
$priority = $proc.PriorityClass
$affinity = $proc.ProcessorAffinity
$settings = @{}
$names = 'OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS','PYTHONDONTWRITEBYTECODE'
foreach ($name in $names) { $settings[$name] = [Environment]::GetEnvironmentVariable($name,'Process') }
$cmdName = $args[0]
$cmdArguments = @($args | Select-Object -Skip 1)
Push-Location (Join-Path $PSScriptRoot '..')
try {
    $proc.PriorityClass = 'BelowNormal'
    $mask = $affinity.ToInt64()
    if (($mask -band 256) -ne 0) { $proc.ProcessorAffinity = 256 }
    else { $proc.ProcessorAffinity = ($mask -band (-$mask)) }
    foreach ($name in $names) { [Environment]::SetEnvironmentVariable($name,'1','Process') }
    & $cmdName @cmdArguments
    $ret = $LASTEXITCODE
} finally {
    foreach ($name in $names) { [Environment]::SetEnvironmentVariable($name,$settings[$name],'Process') }
    $proc.ProcessorAffinity = $affinity
    $proc.PriorityClass = $priority
    Pop-Location
}
exit $ret
