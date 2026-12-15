import SmoothMomentProof.AnalyticCount

open Finset Filter
open scoped Topology BigOperators

noncomputable def SmoothMoment.floorError (k : ℕ) : ℝ :=
  ∑ p ∈ primeBand k, ((k : ℝ)^2 / (p : ℝ) - ((k^2 / p : ℕ) : ℝ))

theorem SmoothMoment.floorError_bounds (k : ℕ) :
    0 ≤ floorError k ∧ floorError k ≤ ((primeBand k).card : ℝ) := by
  have hfloor (p : ℕ) : ⌊(k : ℝ)^2 / (p : ℝ)⌋₊ = k^2 / p := by
    rw [Nat.floor_div_natCast, ← Nat.cast_pow, Nat.floor_natCast]
  constructor
  · unfold floorError
    refine Finset.sum_nonneg ?_
    intro p _
    rw [← hfloor]
    exact sub_nonneg.mpr (Nat.floor_le (by positivity))
  · unfold floorError
    calc
      _ ≤ ∑ p ∈ primeBand k, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro p _
        rw [← hfloor]
        linarith [Nat.lt_floor_add_one ((k : ℝ)^2 / (p : ℝ))]
      _ = _ := by simp

theorem SmoothMoment.primeBand_card_le (k : ℕ) :
    (primeBand k).card ≤ Nat.primeCounting (k^2) := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_le_card ?_
  intro p hp
  simp only [primeBand, mem_filter, mem_Ioc] at hp
  exact Nat.mem_primesLE.mpr ⟨hp.1.2, hp.2⟩

theorem SmoothMoment.floorError_limit :
    Tendsto (fun k : ℕ => floorError k / (k : ℝ)^2) atTop (nhds 0) := by
  have hNat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun k : ℕ => (k : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hNat
  have hv : Tendsto (fun k : ℕ => (Real.log 4 + 1) / Real.log ((k : ℝ)^2)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      ((Real.tendsto_log_atTop.comp hPow).inv_tendsto_atTop.const_mul (Real.log 4 + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    exact div_nonneg (floorError_bounds k).1 (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (2 : ℕ),
      hPow.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))]
      with k hk hπ
    have hkR : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    have hΔ : 0 < (k : ℝ)^2 := by positivity
    have hp : (Nat.primeCounting (k^2) : ℝ) ≤
        (Real.log 4 + 1) * (k : ℝ)^2 / Real.log ((k : ℝ)^2) := by
      change (Nat.primeCounting ⌊(k : ℝ)^2⌋₊ : ℝ) ≤
        (Real.log 4 + 1) * (k : ℝ)^2 / Real.log ((k : ℝ)^2) at hπ
      rw [← Nat.cast_pow, Nat.floor_natCast] at hπ
      simpa only [Nat.cast_pow] using hπ
    apply (div_le_iff₀ hΔ).2
    calc
      floorError k ≤ ((primeBand k).card : ℝ) := (floorError_bounds k).2
      _ ≤ (Nat.primeCounting (k^2) : ℝ) := by exact_mod_cast primeBand_card_le k
      _ ≤ _ := by simpa [mul_div_right_comm] using hp

theorem SmoothMoment.smooth_ratio_limit :
    Tendsto (fun k : ℕ => count (k^2) k / (k : ℝ)^2) atTop (nhds (1 - Real.log 2)) := by
  have hlim := (tendsto_const_nhds (x := (1 : ℝ)).sub reciprocal_band_limit).add floorError_limit
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hpow : (k : ℝ)^2 ≠ 0 := by positivity
  have heq : floorError k =
      (k : ℝ)^2 * (∑ p ∈ primeBand k, (1 / (p : ℝ))) -
        (∑ p ∈ primeBand k, ((k^2 / p : ℕ) : ℝ)) := by
    unfold floorError
    simp only [Finset.sum_sub_distrib, Finset.mul_sum, mul_one_div]
  rw [heq]
  rw [sub_div, mul_div_cancel_left₀ _ hpow]
  have hpart := count_partition k hk
  field_simp
  linarith
