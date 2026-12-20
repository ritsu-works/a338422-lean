/- Arithmetic verification by blocks, adapted from the A338423 proof by @cdev9
   in lefttosolve2/open-math-agents (Apache-2.0). -/
import Numbers

namespace Square
open OMA.S_oeis_a338423 OMA.Aux338423

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem blk0 : allB 5 (fun i => checkN (5 * 0 + i + 3)) = true := by decide +kernel
theorem blk5 : allB 5 (fun i => checkN (5 * 5 + i + 3)) = true := by decide +kernel
theorem blk10 : allB 5 (fun i => checkN (5 * 10 + i + 3)) = true := by decide +kernel
theorem blk15 : allB 5 (fun i => checkN (5 * 15 + i + 3)) = true := by decide +kernel
theorem blk20 : allB 5 (fun i => checkN (5 * 20 + i + 3)) = true := by decide +kernel
theorem blk25 : allB 5 (fun i => checkN (5 * 25 + i + 3)) = true := by decide +kernel
theorem blk30 : allB 5 (fun i => checkN (5 * 30 + i + 3)) = true := by decide +kernel
theorem blk35 : allB 5 (fun i => checkN (5 * 35 + i + 3)) = true := by decide +kernel
theorem blk40 : allB 5 (fun i => checkN (5 * 40 + i + 3)) = true := by decide +kernel
theorem blk45 : allB 5 (fun i => checkN (5 * 45 + i + 3)) = true := by decide +kernel
theorem blk50 : allB 5 (fun i => checkN (5 * 50 + i + 3)) = true := by decide +kernel
theorem blk55 : allB 5 (fun i => checkN (5 * 55 + i + 3)) = true := by decide +kernel
theorem blk60 : allB 5 (fun i => checkN (5 * 60 + i + 3)) = true := by decide +kernel
theorem blk65 : allB 5 (fun i => checkN (5 * 65 + i + 3)) = true := by decide +kernel
theorem blk70 : allB 5 (fun i => checkN (5 * 70 + i + 3)) = true := by decide +kernel
theorem blk75 : allB 5 (fun i => checkN (5 * 75 + i + 3)) = true := by decide +kernel
theorem blk80 : allB 5 (fun i => checkN (5 * 80 + i + 3)) = true := by decide +kernel
theorem blk85 : allB 5 (fun i => checkN (5 * 85 + i + 3)) = true := by decide +kernel
theorem blk90 : allB 5 (fun i => checkN (5 * 90 + i + 3)) = true := by decide +kernel
theorem blk95 : allB 5 (fun i => checkN (5 * 95 + i + 3)) = true := by decide +kernel
theorem blk100 : allB 5 (fun i => checkN (5 * 100 + i + 3)) = true := by decide +kernel
theorem blk105 : allB 5 (fun i => checkN (5 * 105 + i + 3)) = true := by decide +kernel
theorem blk110 : allB 5 (fun i => checkN (5 * 110 + i + 3)) = true := by decide +kernel
theorem blk115 : allB 5 (fun i => checkN (5 * 115 + i + 3)) = true := by decide +kernel
theorem blk120 : allB 5 (fun i => checkN (5 * 120 + i + 3)) = true := by decide +kernel
theorem blk125 : allB 5 (fun i => checkN (5 * 125 + i + 3)) = true := by decide +kernel
end Square
