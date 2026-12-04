# Regenerate the listings, require them byte-identical to the shipped ones, then run every
# executable check of this supplement. One Node.js process at a time, old-space heap 1,536 MiB.
# Usage (PowerShell 5.1 or 7, Node.js 24, no packages), from any directory:
#   ./run-checks.ps1                  # everything
#   ./run-checks.ps1 -SkipMutations   # omit the four mutation campaigns
# Each step writes results/<name>.log; the mutation campaigns also write results/*.tsv.
param([switch]$SkipMutations)
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
try {
  New-Item -ItemType Directory -Force -Path 'results' | Out-Null
  function Step([string]$name, [string[]]$arguments) {
    Write-Output ('Running ' + $name)
    & node --max-old-space-size=1536 @arguments > (Join-Path $PSScriptRoot ('results/' + $name + '.log'))
    if ($LASTEXITCODE -ne 0) { throw ('Failed: ' + $name) }
  }
  $listings = @(
    'machines/LISTINGS/U.json',
    'machines/LISTINGS/compact-evaluator.json', 'machines/LISTINGS/compact-quote.hex',
    'machines/selector/LISTINGS/V.json',
    'machines/selector/LISTINGS/compact-evaluator.json', 'machines/selector/LISTINGS/compact-quote.hex',
    'machines/selector/LISTINGS/receiver.rows.json')
  $before = @{}
  foreach ($f in $listings) { $before[$f] = (Get-FileHash -Algorithm SHA256 -LiteralPath $f).Hash }
  Step 'generate-U' @('machines/universal-machine.mjs')
  Step 'generate-R1' @('machines/compact-evaluator.mjs')
  Step 'generate-V' @('machines/selector/v-machine.mjs')
  Step 'generate-R2' @('machines/selector/compact-evaluator.mjs')
  Step 'generate-receiver' @('machines/receiver-machine.mjs', '10000000000', '1000000', 'machines/selector/LISTINGS/receiver.rows.json')
  foreach ($f in $listings) {
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $f).Hash -ne $before[$f]) { throw ('Regenerated listing differs: ' + $f) }
  }
  Write-Output 'Regenerated listings are byte-identical to the shipped listings.'
  Step 'instances' @('instances.mjs')
  Step 'geometry-r1' @('machines/check-geometry.mjs')
  Step 'geometry-r2' @('machines/check-geometry.mjs', '--selector')
  Step 'selector' @('machines/check-selector.mjs')
  Step 'valuation' @('machines/test-valuation.mjs')
  Step 'u1' @('machines/test-u1.mjs')
  Step 'physical' @('machines/test-physical.mjs')
  Step 'receiver' @('machines/test-receiver.mjs')
  Step 'low-bit' @('machines/test-low-bit.mjs')
  Step 'whole-repetition-r1' @('machines/test-compact-evaluator.mjs')
  Step 'whole-repetition-r2' @('machines/selector/test-evaluator.mjs')
  Step 'literal-loads' @('machines/test-instances.mjs')
  Step 'codec-boundary' @('codec-boundary.mjs')
  Step 'audit-r1' @('audit.mjs', 'r1')
  Step 'audit-r2' @('audit.mjs', 'r2')
  if (-not $SkipMutations) {
    Step 'mutations-r1' @('mutations.mjs', 'r1')
    Step 'mutations-r2' @('mutations.mjs', 'r2')
    Step 'mutations-family' @('mutations.mjs', 'family')
    Step 'table-mutations' @('table-mutations.mjs')
  }
  Write-Output 'All steps passed.'
} finally { Pop-Location }
