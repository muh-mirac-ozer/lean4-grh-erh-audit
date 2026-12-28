import New.Reduction.OneSidedBound
import New.Determinant.Twist.LongForms

/-!
# Sharpened Quantitative Bounds (`[ORIGINAL]`)

Builds on `[UPSTREAM-RH]` (`New.Reduction.OneSidedBound`,
`New.Determinant.Twist.LongForms`) with strictly tighter proved constants and zero `sorry`:

1. `eventually_primeRemainder_le_sharp`: eliminates the coarse `⌊y⌋ ≥ y / 2` factor of `2`
   and the `+ 26 / y` floor loss in `New.eventually_primeRemainder_le_mul_rpow`, improving
   `128 * φ(q₀) + 32` down to `(64 * φ(q₀) + 3 + η)` for EVERY `η > 0`.
2. `integral_forms_long_sharp`: tightens the Theorem C error multiplier in
   `New.Data.integral_forms_long` from `3` down to `2` using
   `New.Data.integral_forms_long_with_completion_cost`.
-/

namespace OriginalExtensions

open Filter Real New

/-- For any `α > 1` and `-1 ≤ t ≤ 0`, sufficiently large real `y` satisfy
`(⌊y⌋₊ : ℝ) ^ t ≤ α * y ^ t`. This sharpens the coarse factor `2` in
`New.natFloor_rpow_le_two_mul_rpow`. -/
lemma eventually_natFloor_rpow_le_mul_rpow {α t : ℝ} (hα : 1 < α)
    (ht_ge : -1 ≤ t) (ht_le : t ≤ 0) :
    ∀ᶠ y : ℝ in atTop, (⌊y⌋₊ : ℝ) ^ t ≤ α * y ^ t := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  set c : ℝ := α⁻¹ with hc_def
  have hc_lt : c < 1 := inv_lt_one_of_one_lt₀ hα
  have hc_pos : 0 < c := inv_pos.mpr hα_pos
  have hgap : 0 < 1 - c := sub_pos.mpr hc_lt
  filter_upwards [eventually_ge_atTop (max 2 (1 / (1 - c)))] with y hy
  have hy2 : 2 ≤ y := (le_max_left _ _).trans hy
  have hy_pos : 0 < y := two_pos.trans_le hy2
  have hy_big : 1 / (1 - c) ≤ y := (le_max_right _ _).trans hy
  have hcy_le : c * y ≤ (⌊y⌋₊ : ℝ) := by
    have h1 : 1 ≤ y * (1 - c) := (div_le_iff₀ hgap).mp hy_big
    linarith [Nat.sub_one_lt_floor y]
  have h1 : (⌊y⌋₊ : ℝ) ^ t ≤ (c * y) ^ t :=
    rpow_le_rpow_of_nonpos (mul_pos hc_pos hy_pos) hcy_le ht_le
  have h2 : (c * y) ^ t = c ^ t * y ^ t := mul_rpow hc_pos.le hy_pos.le
  have h3 : c ^ t ≤ c ^ (-1 : ℝ) :=
    rpow_le_rpow_of_exponent_ge hc_pos hc_lt.le ht_ge
  have h4 : c ^ (-1 : ℝ) = α := by rw [rpow_neg_one, hc_def, inv_inv]
  calc (⌊y⌋₊ : ℝ) ^ t
      ≤ c ^ t * y ^ t := by rwa [← h2]
    _ ≤ c ^ (-1 : ℝ) * y ^ t := mul_le_mul_of_nonneg_right h3 (rpow_nonneg hy_pos.le t)
    _ = α * y ^ t := by rw [h4]

/-- **Sharpened one-sided prime remainder bound (`[ORIGINAL]`).**
Improves `New.eventually_primeRemainder_le_mul_rpow`'s constant `128 * φ(q₀) + 32`
to `64 * φ(q₀) + 3 + η` for every `η > 0` (more than a 2× reduction in the leading
coefficient and complete elimination of the `+ 26` floor loss). -/
theorem eventually_primeRemainder_le_sharp {q₀ : ℕ} [NeZero q₀] (hq₀ : 18480 ∣ q₀) {d : ℕ}
    [hd_prime : Fact d.Prime] (hd : d ≡ q₀ / 2 - 1 [MOD q₀])
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ y : ℝ in atTop,
      primeRemainder d q₀ y ≤ (64 * (q₀.totient : ℝ) + 3 + η) * y ^ (-1 / 2 + ε) := by
  have hq₀_even : 2 ∣ q₀ := Nat.dvd_trans (by decide) hq₀
  let P : Parameters :=
    { q₀ := q₀
      d := d
      dvd_q₀ := hq₀
      d_prime := hd_prime.out
      q₀_dvd_and_not_dvd := dvd_two_mul_succ_and_not_dvd_succ (NeZero.pos q₀) hq₀_even hd }
  obtain ⟨δ, hδ, hδ_lt, hδε⟩ : ∃ δ > (0 : ℝ), δ < 1 / 100 ∧ 6 * δ ≤ ε := by
    refine ⟨min (1 / 200) (ε / 6), by positivity, ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by norm_num)
    · exact (le_div_iff₀' (by norm_num)).mp (min_le_right _ _)
  set C : ℝ := 64 * (q₀.totient : ℝ) + 3 with hC_def
  set t : ℝ := -1 / 2 + 6 * δ with ht_def
  have hC_pos : 0 < C := by positivity
  have ht_ge : -1 ≤ t := by linarith only [ht_def, hδ]
  have ht_le : t ≤ 0 := by linarith only [ht_def, hδ_lt]
  have hα_gt : 1 < 1 + (η / 2) / C := by
    have : 0 < (η / 2) / C := by positivity
    linarith
  have h_int : ∀ᶠ y : ℝ in atTop, primeRemainder d q₀ ⌊y⌋₊ ≤ C * (⌊y⌋₊ : ℝ) ^ t :=
    tendsto_nat_floor_atTop.eventually (eventually_primeRemainder_natCast_le P hδ hδ_lt)
  have h_floor_mul : ∀ᶠ y : ℝ in atTop,
      (⌊y⌋₊ : ℝ) ^ t ≤ (1 + (η / 2) / C) * y ^ t :=
    eventually_natFloor_rpow_le_mul_rpow hα_gt ht_ge ht_le
  -- `26 / y ≤ (η / 2) * y ^ t` for large `y`, because `t + 1 = 1/2 + 6δ > 0`.
  have h_tail : ∀ᶠ y : ℝ in atTop, 26 / y ≤ (η / 2) * y ^ t := by
    have hpos_exp : 0 < t + 1 := by linarith only [ht_def, hδ]
    have hlim : Tendsto (fun y : ℝ => y ^ (t + 1)) atTop atTop :=
      tendsto_rpow_atTop hpos_exp
    filter_upwards [hlim.eventually (eventually_ge_atTop (52 / η)), eventually_gt_atTop (0 : ℝ)]
      with y hy hy_pos
    have hmul : 26 ≤ (η / 2) * y ^ (t + 1) := by
      have : (52 / η) * (η / 2) = 26 := by field_simp; ring
      nlinarith
    rw [div_le_iff₀ hy_pos]
    calc (26 : ℝ)
        ≤ (η / 2) * y ^ (t + 1) := hmul
      _ = (η / 2) * (y ^ t * y) := by rw [rpow_add hy_pos, rpow_one]
      _ = (η / 2) * y ^ t * y := by ring
  filter_upwards [h_int, h_floor_mul, h_tail, eventually_ge_atTop (2 : ℝ)]
    with y hy_int hy_fm hy_tail hy2
  have hy1 : 1 ≤ y := one_le_two.trans hy2
  calc primeRemainder d q₀ y
      ≤ primeRemainder d q₀ ⌊y⌋₊ + 26 / y :=
        sub_le_iff_le_add'.1 (primeRemainder_sub_primeRemainder_floor_le hy2)
    _ ≤ C * ((1 + (η / 2) / C) * y ^ t) + (η / 2) * y ^ t :=
        add_le_add (hy_int.trans (mul_le_mul_of_nonneg_left hy_fm hC_pos.le)) hy_tail
    _ = (C + η) * y ^ t := by
        field_simp [hC_pos.ne']
        ring
    _ ≤ (C + η) * y ^ (-1 / 2 + ε) :=
        mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_exponent_le hy1 (add_le_add le_rfl hδε))
          (by linarith)

/-- **Sharpened Theorem C — explicit `2 * b` error (`[ORIGINAL]`).**
Keeps the exact `2 * D.b` absorption from `New.Data.mul_completion_cost_le` explicit
instead of enlarging it to `2 * (D.f * D.a * D.logB ^ 4)`. -/
theorem integral_forms_long_explicit_two_b {P : Parameters} {D : Data P} {n : ℕ}
    {y : Fin n → D.targetForms} {δ c : ℝ} (hy : LinearIndependent ℂ y)
    (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - D.f * D.a * D.logB ^ 4 - 2 * D.b) ≤ c + 2 * δ := by
  have h_long := Data.integral_forms_long_with_completion_cost hy hδ hc
  have h_completion := Data.mul_completion_cost_le (D := D) hn
  linarith

/-- **Sharpened Theorem C (`[ORIGINAL]`).**
Improves the error multiplier in `New.Data.integral_forms_long` from `3` down to `2`
(`d * (H - 2 * f * a * log⁴ b) ≤ c + 2 * δ`) directly from
`integral_forms_long_explicit_two_b`. -/
theorem integral_forms_long_sharp {P : Parameters} {D : Data P} {n : ℕ}
    {y : Fin n → D.targetForms} {δ c : ℝ} (hy : LinearIndependent ℂ y)
    (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 2 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ := by
  have h_exp := integral_forms_long_explicit_two_b hy hn hδ hc
  have h_two_b : 2 * D.b ≤ D.f * D.a * D.logB ^ 4 := D.le_of_hasLogBound
  have h_mul : D.targetDim * (2 * D.b) ≤ D.targetDim * (D.f * D.a * D.logB ^ 4) :=
    mul_le_mul_of_nonneg_left h_two_b D.targetDim.cast_nonneg
  linarith

end OriginalExtensions
