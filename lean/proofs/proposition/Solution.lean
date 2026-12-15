import Target
import SmoothMomentProof.Density

open Filter
open scoped Topology BigOperators

theorem SmoothMoment.disprove_of_density (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1)
    (hDensity : Tendsto (fun k : ℕ => count (k^2) k / (k : ℝ)^2) atTop (nhds c)) :
    ¬ wishpool_target_prop := by
  classical
  intro h
  change ∀ (r : ℕ) (α c : ℝ), 0 < r → 1 ≤ α →
      let cutoff : ℕ → ℝ := fun k => (k : ℝ) ^ α
      let indices : ℕ → Finset ℕ := fun k => Finset.Icc 1 (Nat.floor (cutoff k))
      Tendsto (fun k : ℕ =>
        (((indices k).filter (fun m => m.maxPrimeFac ≤ k)).card : ℝ) / cutoff k)
        atTop (nhds c) →
      let blockCount : ℕ → ℕ → ℕ := fun n k =>
        ((Finset.Icc 1 r).filter (fun i => (n + i).maxPrimeFac ≤ k)).card
      Tendsto (fun k : ℕ =>
        (∑ n ∈ indices k, (blockCount n k : ℝ) ^ (2 : ℕ)) /
          ((r : ℝ) ^ (2 : ℕ) * cutoff k)) atTop (nhds (c ^ (2 : ℕ))) at h
  have hrpow (k : ℕ) : (k : ℝ) ^ (2 : ℝ) = (k : ℝ) ^ (2 : ℕ) := by
    exact Real.rpow_natCast (k : ℝ) 2
  have hfloor (k : ℕ) : Nat.floor ((k : ℝ)^2) = k^2 := by
    rw [← Nat.cast_pow, Nat.floor_natCast]
  have h₂ := h 1 2 c (by decide) (by norm_num) (by
    simpa only [hrpow, hfloor, count] using hDensity)
  dsimp only at h₂
  simp only [hrpow, hfloor, Nat.cast_one, one_pow, one_mul, block_one_sq] at h₂
  let e : ℕ → ℝ := fun k => (indicator k (k^2 + 1) - indicator k 1) / (k : ℝ)^2
  have hInv : Tendsto (fun k : ℕ => 1 / (k : ℝ)^2) atTop (nhds 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have he : Tendsto e atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hInv.neg) hInv
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      have hden : 0 ≤ (k : ℝ)^2 := sq_nonneg _
      rw [show -((k : ℝ)^2)⁻¹ = (-1 : ℝ) / (k : ℝ)^2 by ring]
      exact div_le_div_of_nonneg_right (by
        linarith [(indicator_bounds k (k^2 + 1)).1, (indicator_bounds k 1).2]) hden
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      exact div_le_div_of_nonneg_right (by
        linarith [(indicator_bounds k (k^2 + 1)).2, (indicator_bounds k 1).1]) (sq_nonneg _)
  have hsum : Tendsto
      (fun k : ℕ => (∑ n ∈ Finset.Icc 1 (k^2), indicator k (n+1)) / (k : ℝ)^2)
      atTop (nhds c) := by
    have hsum := hDensity.add he
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hksq : 1 ≤ k^2 := by nlinarith
    rw [shift_error k (k^2) hksq, add_div]
  have hc := tendsto_nhds_unique hsum h₂
  nlinarith [mul_pos hc₀ (sub_pos.mpr hc₁)]

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  SmoothMoment.disprove_of_density (1 - Real.log 2)
    (by linarith [Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)])
    (by linarith [Real.log_pos (x := 2) (by norm_num)])
    SmoothMoment.smooth_ratio_limit
