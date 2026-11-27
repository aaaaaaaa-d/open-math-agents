import OMAStatements.S_oeis_a248121
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals

/-!
Complete proof of both conjectures in OEIS A248121.
Source: https://oeis.org/A248121
Related prior conjecture: https://oeis.org/A264938 (negative-index extension).

Developed with assistance from ChatGPT (GPT-6 Astra Pro), 2026-11-27.
No claim of priority is made. Target toolchain: Lean 4.33.1;
Mathlib commit: 0df444a360eaa60ab8c11dca51a86af692955474.

The original expression involving Real.pi and integer floor is used throughout.
The closed formula is proved, never assumed or used as the sequence definition.
-/

/-! Algebraic consequences of the closed formula for OEIS A248121. -/

namespace A248121

def closed (n : ℕ) : ℤ := 2 * (n : ℤ)^2 + ((2*n)/3 : ℕ)

theorem closed_recurrence_add (n : ℕ) :
    closed (n+5) = 2*closed (n+4) - closed (n+3) + closed (n+2)
      - 2*closed (n+1) + closed n := by
  have h0 : (2*(n+3))/3 = (2*n)/3 + 2 := by omega
  have h1 : (2*(n+4))/3 = (2*(n+1))/3 + 2 := by omega
  have h2 : (2*(n+5))/3 = (2*(n+2))/3 + 2 := by omega
  simp only [closed, h0, h1, h2, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem closed_recurrence {n : ℕ} (hn : 6 ≤ n) :
    closed n = 2*closed (n-1) - closed (n-2) + closed (n-3)
      - 2*closed (n-4) + closed (n-5) := by
  have h := closed_recurrence_add (n-5)
  have h5 : n-5+5 = n := by omega
  have h4 : n-5+4 = n-1 := by omega
  have h3 : n-5+3 = n-2 := by omega
  have h2 : n-5+2 = n-3 := by omega
  have h1 : n-5+1 = n-4 := by omega
  simpa only [h5, h4, h3, h2, h1] using h

end A248121

namespace A248121

theorem floor_from_bounds {n : ℕ} {x : ℝ}
    (hl : 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) / 3 < x)
    (hu : x < 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) / 3 + 1 / 3) :
    ⌊x⌋ = closed n := by
  have hd := Nat.mod_add_div (2 * n) 3
  have hrem : (2 * n) % 3 ≤ 2 := by omega
  have hdR : (((2 * n) % 3 : ℕ) : ℝ) +
      3 * (((2 * n) / 3 : ℕ) : ℝ) = 2 * (n : ℝ) := by
    exact_mod_cast hd
  have hrR : (((2 * n) % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hrem
  have hr0 : (0 : ℝ) ≤ (((2 * n) % 3 : ℕ) : ℝ) := by positivity
  have hc : ((closed n : ℤ) : ℝ) =
      2 * (n : ℝ) ^ 2 + (((2 * n) / 3 : ℕ) : ℝ) := by
    simp only [closed, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_pow, Int.cast_natCast]
  apply Int.floor_eq_iff.mpr
  rw [hc]
  constructor <;> linarith

end A248121

/-!
# A248121: the reciprocal Basel remainder

The sequence is defined from the original expression involving `Real.pi`.
The zero-th coefficient is set to zero, so the generating series starts at one.
-/

open Filter Topology

namespace A248121

noncomputable section

noncomputable def deviation (n : ℕ) : ℝ :=
  1 / (n : ℝ) - Real.pi ^ 2 / 6 +
    ∑ k ∈ Finset.range (n + 1), 1 / (k : ℝ) ^ 2

noncomputable def seq (n : ℕ) : ℤ :=
  if n = 0 then 0 else ⌊1 / deviation n⌋

def upper (n : ℕ) : ℝ := 3 / (2 * (n : ℝ) * (3 * (n : ℝ) + 1))

def lower (n : ℕ) : ℝ := 3 / (6 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1)

def step (n : ℕ) : ℝ := 1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2)

theorem deviation_step {n : ℕ} (hn : 1 ≤ n) :
    deviation n - deviation (n + 1) = step n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [deviation, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, step]
  field_simp (disch := positivity)
  ring

theorem upper_step {n : ℕ} (hn : 1 ≤ n) :
    upper n - upper (n + 1) - step n =
      2 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2 * (3 * (n : ℝ) + 1) *
        (3 * (n : ℝ) + 4)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [upper, step, Nat.cast_add, Nat.cast_one]
  field_simp (disch := positivity)
  ring

theorem lower_step {n : ℕ} (hn : 1 ≤ n) :
    lower n - lower (n + 1) - step n =
      -(4 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 9) /
        ((n : ℝ) * ((n : ℝ) + 1) ^ 2 *
          (6 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) *
          (6 * (n : ℝ) ^ 2 + 14 * (n : ℝ) + 9)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [lower, step, Nat.cast_add, Nat.cast_one]
  field_simp (disch := positivity)
  ring

theorem deviation_tendsto : Tendsto deviation atTop (𝓝 0) := by
  have hs := (tendsto_add_atTop_iff_nat 1).2 hasSum_zeta_two.tendsto_sum_nat
  have hi : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  unfold deviation
  have heq : (0 : ℝ) - Real.pi ^ 2 / 6 + Real.pi ^ 2 / 6 = 0 := by ring
  exact heq ▸ ((hi.sub (tendsto_const_nhds (x := Real.pi ^ 2 / 6))).add hs)

theorem upper_tendsto : Tendsto upper atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have h1 := tendsto_atTop_add_const_right atTop (1 : ℝ)
    (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
  have hd := (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_atTop₀ h1
  have hi := (tendsto_inv_atTop_zero.comp hd).const_mul (3 : ℝ)
  unfold upper
  simpa [div_eq_mul_inv, Function.comp_def] using hi

theorem lower_tendsto : Tendsto lower atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop := by
    simpa only [pow_two] using hn.atTop_mul_atTop₀ hn
  have hsum := (hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 6)).atTop_add_atTop
    (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hd := tendsto_atTop_add_const_right atTop (1 : ℝ) hsum
  have hi := (tendsto_inv_atTop_zero.comp hd).const_mul (3 : ℝ)
  unfold lower
  simpa [div_eq_mul_inv, Function.comp_def] using hi

private theorem positive_of_strict_decrease {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hstep : ∀ n, f (n + 1) < f n) (n : ℕ) :
    0 < f n := by
  have ha : Antitone f := antitone_nat_of_succ_le (fun n => (hstep n).le)
  exact lt_of_le_of_lt (ha.le_of_tendsto hf (n + 1)) (hstep n)

theorem deviation_lt_upper {n : ℕ} (hn : 1 ≤ n) : deviation n < upper n := by
  have ht : Tendsto (fun k : ℕ => upper (k + 1) - deviation (k + 1)) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat (f := fun k => upper k - deviation k) 1).2
    simpa only [sub_zero] using upper_tendsto.sub deviation_tendsto
  have hs : ∀ k : ℕ,
      upper (k + 1 + 1) - deviation (k + 1 + 1) <
        upper (k + 1) - deviation (k + 1) := by
    intro k
    have hk : 1 ≤ k + 1 := by omega
    have hdiff := deviation_step hk
    have hup : 0 < upper (k + 1) - upper (k + 1 + 1) - step (k + 1) := by
      rw [upper_step hk]
      positivity
    linarith
  have hp := positive_of_strict_decrease ht hs (n - 1)
  rw [Nat.sub_add_cancel hn] at hp
  linarith

theorem lower_lt_deviation {n : ℕ} (hn : 1 ≤ n) : lower n < deviation n := by
  have ht : Tendsto (fun k : ℕ => deviation (k + 1) - lower (k + 1)) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat (f := fun k => deviation k - lower k) 1).2
    simpa only [sub_zero] using deviation_tendsto.sub lower_tendsto
  have hs : ∀ k : ℕ,
      deviation (k + 1 + 1) - lower (k + 1 + 1) <
        deviation (k + 1) - lower (k + 1) := by
    intro k
    have hk : 1 ≤ k + 1 := by omega
    have hdiff := deviation_step hk
    have hlo : lower (k + 1) - lower (k + 1 + 1) - step (k + 1) < 0 := by
      rw [lower_step hk]
      apply div_neg_of_neg_of_pos
      · have : (0 : ℝ) < 4 * (↑(k + 1) : ℝ) ^ 2 + 8 * (↑(k + 1) : ℝ) + 9 := by
          positivity
        linarith
      · positivity
    linarith
  have hp := positive_of_strict_decrease ht hs (n - 1)
  rw [Nat.sub_add_cancel hn] at hp
  linarith

theorem deviation_pos {n : ℕ} (hn : 1 ≤ n) : 0 < deviation n := by
  have hl : 0 < lower n := by unfold lower; positivity
  exact hl.trans (lower_lt_deviation hn)

theorem reciprocal_bounds {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) / 3 < 1 / deviation n ∧
      1 / deviation n < 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) / 3 + 1 / 3 := by
  have hl : 0 < lower n := by unfold lower; positivity
  have hu := one_div_lt_one_div_of_lt (deviation_pos hn) (deviation_lt_upper hn)
  have hd := one_div_lt_one_div_of_lt hl (lower_lt_deviation hn)
  have heqU : 1 / upper n = 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) / 3 := by
    rw [upper, one_div_div]
    ring
  have heqL : 1 / lower n = 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) / 3 + 1 / 3 := by
    rw [lower, one_div_div]
    ring
  exact ⟨heqU ▸ hu, heqL ▸ hd⟩

theorem seq_eq_closed (n : ℕ) : seq n = closed n := by
  by_cases hn : n = 0
  · simp [hn, seq, closed]
  · have hn' : 1 ≤ n := by omega
    have hb := reciprocal_bounds hn'
    simp only [seq, if_neg hn]
    exact floor_from_bounds hb.1 hb.2

theorem seq_recurrence {n : ℕ} (hn : 6 ≤ n) :
    seq n = 2 * seq (n - 1) - seq (n - 2) + seq (n - 3) -
      2 * seq (n - 4) + seq (n - 5) := by
  simp only [seq_eq_closed]
  exact closed_recurrence hn

end

end A248121

/-! The exact ordinary generating function, derived coefficient by coefficient. -/

namespace A248121

open PowerSeries

theorem generating_function_of_recurrence (a : ℕ → ℤ)
    (h0 : a 0 = 0) (h1 : a 1 = 2) (h2 : a 2 = 9)
    (h3 : a 3 = 20) (h4 : a 4 = 34) (h5 : a 5 = 53)
    (hr : ∀ n : ℕ, 6 ≤ n →
      a n = 2 * a (n-1) - a (n-2) + a (n-3) - 2 * a (n-4) + a (n-5)) :
    (1 - (X : PowerSeries ℤ)) ^ 3 * (1 + X + X ^ 2) * mk a =
      X * (X + 1) ^ 2 * (X + 2) := by
  suffices h :
      mk a - C 2 * (X ^ 1 * mk a) + X ^ 2 * mk a - X ^ 3 * mk a
        + C 2 * (X ^ 4 * mk a) - X ^ 5 * mk a =
      C 2 * X ^ 1 + C 5 * X ^ 2 + C 4 * X ^ 3 + X ^ 4 by
    norm_num only [map_ofNat] at h
    convert h using 1 <;> ring
  apply PowerSeries.ext
  intro n
  by_cases hn : n < 6
  · interval_cases n <;>
      simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk,
        coeff_X_pow] <;>
      norm_num [h0, h1, h2, h3, h4, h5]
  · have hn6 : 6 ≤ n := by omega
    have hne1 : n ≠ 1 := by omega
    have hne2 : n ≠ 2 := by omega
    have hne3 : n ≠ 3 := by omega
    have hne4 : n ≠ 4 := by omega
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hn3 : 3 ≤ n := by omega
    have hn4 : 4 ≤ n := by omega
    have hn5 : 5 ≤ n := by omega
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk,
      coeff_X_pow, if_pos hn1, if_pos hn2, if_pos hn3, if_pos hn4, if_pos hn5,
      if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4, mul_zero, add_zero]
    linarith [hr n hn6]

end A248121

namespace A248121

/-- The additional zero-index summand in `deviation` is exactly zero. -/
theorem sum_range_eq_sum_Icc (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), 1 / (k : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2 := by
  rw [Finset.sum_range_eq_add_Ico (fun k : ℕ => 1 / (k : ℝ) ^ 2)
    (by omega : 0 < n + 1)]
  simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), div_zero, zero_add,
    Finset.Ico_add_one_right_eq_Icc]

theorem seq_eq_original (n : ℕ) :
    seq n = if n = 0 then 0 else
      ⌊1 / (1 / (n : ℝ) - Real.pi ^ 2 / 6 +
        ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2)⌋ := by
  simp only [seq, deviation, sum_range_eq_sum_Icc]

end A248121

theorem OMA.solution : type_of% @OMA.S_oeis_a248121.main := by
  have ha : OMA.S_oeis_a248121.a = A248121.seq := by
    funext n
    exact (A248121.seq_eq_original n).symm
  constructor
  · intro n hn
    rw [ha]
    exact A248121.seq_recurrence (by omega)
  · rw [ha]
    exact A248121.generating_function_of_recurrence A248121.seq
      (by norm_num [A248121.seq_eq_closed, A248121.closed])
      (by norm_num [A248121.seq_eq_closed, A248121.closed])
      (by norm_num [A248121.seq_eq_closed, A248121.closed])
      (by norm_num [A248121.seq_eq_closed, A248121.closed])
      (by norm_num [A248121.seq_eq_closed, A248121.closed])
      (by norm_num [A248121.seq_eq_closed, A248121.closed])
      (fun n hn => A248121.seq_recurrence hn)
