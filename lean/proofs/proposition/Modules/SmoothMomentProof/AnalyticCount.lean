import SmoothMomentProof.SmoothCount
import SmoothMomentProof.MertensSecond

open Finset Filter
open scoped Topology BigOperators

noncomputable def SmoothMoment.primeReciprocal (x : ℝ) : ℝ :=
  ∑ p ∈ (Icc 0 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))

theorem SmoothMoment.reciprocal_band_eq (k : ℕ) (hk : 1 ≤ k) :
    (∑ p ∈ primeBand k, (1 / (p : ℝ))) =
      primeReciprocal ((k : ℝ)^2) - primeReciprocal (k : ℝ) := by
  have hk₂ : k ≤ k^2 := by nlinarith
  have hsub : (Icc 0 k).filter Nat.Prime ⊆ (Icc 0 (k^2)).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Icc, Nat.zero_le, true_and] at hp ⊢
    exact ⟨hp.1.trans hk₂, hp.2⟩
  have heq : (Icc 0 (k^2)).filter Nat.Prime \ (Icc 0 k).filter Nat.Prime = primeBand k := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff]
    by_cases hp : p.Prime
    · simp only [mem_filter, mem_Icc, mem_Ioc, Nat.zero_le, true_and, primeBand, hp, and_true]
      omega
    · simp [primeBand, hp]
  unfold primeReciprocal
  rw [← Nat.cast_pow, Nat.floor_natCast, Nat.floor_natCast, ← heq]
  exact eq_sub_of_add_eq (Finset.sum_sdiff hsub)

theorem SmoothMoment.reciprocal_band_limit :
    Tendsto (fun k : ℕ => ∑ p ∈ primeBand k, (1 / (p : ℝ))) atTop (nhds (Real.log 2)) := by
  obtain ⟨B,K,hK,herror⟩ := LeanClassics.MertensSecond.sum_inv_prime_explicit
  let error : ℝ → ℝ := fun x => primeReciprocal x - Real.log (Real.log x) - B
  have small : Tendsto (fun x : ℝ => K / Real.log x) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul K)
  have hlim : Tendsto error atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using small.neg) small
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      exact (abs_le.mp (herror x hx)).1
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      exact (abs_le.mp (herror x hx)).2
  have hNat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun k : ℕ => (k : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hNat
  have hdiff := ((hlim.comp hPow).sub (hlim.comp hNat)).const_add (Real.log 2)
  simp only [sub_self, add_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  have hkR : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlo : 0 < Real.log (k : ℝ) := Real.log_pos hkR
  have hmul : Real.log (Real.log ((k : ℝ)^2)) = Real.log 2 + Real.log (Real.log (k : ℝ)) := by
    rw [Real.log_pow]
    norm_num
    exact Real.log_mul (by norm_num) (ne_of_gt hlo)
  rw [reciprocal_band_eq k (by omega)]
  dsimp [Function.comp_def, error]
  rw [hmul]
  ring
