import P.AdmissibleHeightIndexOfAdaptedBasis_M21329
import P.ResidueCongrMul_M48751

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open NumberField Module Height w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition)
open Fintype (card)

namespace log_height_of_extension_laws

section Norms
variable (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F)
include hL

private theorem one_le_coeff_bound (N : ℕ+) : 1 ≤ w.bound N := ((hL F).2.1 w N 1).1

private theorem log_bound_nonneg (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg (one_le_coeff_bound hL w N)

private theorem log_bound_mul_1 (N M : ℕ+) :
    Real.log (w.bound (N * M)) = Real.log (w.bound N) + Real.log (w.bound M) := by
  rw [((hL F).2.1 w N M).2.1, Real.log_mul (zero_lt_one.trans_le (one_le_coeff_bound hL w N)).ne'
    (zero_lt_one.trans_le (one_le_coeff_bound hL w M)).ne']

private theorem log_bound_pow (N : ℕ+) (k : ℕ) :
    Real.log (w.bound (N ^ k)) = k * Real.log (w.bound N) := by
  induction k with
  | zero =>
    have h := log_bound_mul_1 hL w 1 1
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ k ih =>
    rw [pow_succ, log_bound_mul_1 hL w, ih]
    push_cast
    ring

private theorem place_bound_mono_of_dvd_1 {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (one_le_coeff_bound hL w N)) (one_le_coeff_bound hL w _)

private theorem log_local_height_bound_mono (N : ℕ+) {S S' : ℕ} (h : S ≤ S') :
    Real.log (w.bound (local_log_height N S)) ≤ Real.log (w.bound (local_log_height N S')) := by
  refine Real.log_le_log (zero_lt_one.trans_le (one_le_coeff_bound hL w _)) (place_bound_mono_of_dvd_1 hL w ?_)
  simp only [local_log_height, PNat.pow_coe, PNat.mul_coe]
  refine (pow_dvd_pow_of_dvd (mul_dvd_mul_left _ ?_) S).trans (pow_dvd_pow _ h)
  simp only [counting_profile_condition_factorial, PNat.mk_coe]
  exact Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by norm_num) h)

private theorem norm_prod_1 {ι : Type} [Fintype ι] (f : ι → F) :
    w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h1 : w.norm 1 = 1 := by
    have h := ((hL F).1 w 1 1).1
    rw [one_mul] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let φ : F →* ℝ := { toFun := w.norm, map_one' := h1, map_mul' := fun x y => ((hL F).1 w x y).1 }
  exact map_prod φ f Finset.univ

private theorem place_norm_positive {x : F} (hx : x ≠ 0) : 0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x 1).2.2.1 fun h => hx ((((hL F).1 w x 1).2.2.2.1).1 h.symm)

private theorem local_height_le_log_residue_norm {ι : Type} (x : ι → F) : local_height_1 w x ≤ w.log_residue_norm := by
  unfold local_height_1
  split_ifs
  · exact le_rfl
  · exact ((hL F).2.1 w 1 1).2.2.1

end Norms

private theorem finite_place_one_add_eq_one_1 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F}
    (hy : v y < 1) : v (1 + y) = 1 := by
  have h1 : v 1 = 1 := by rw [FinitePlace.coe_apply]; exact map_one _
  have hn : v (-y) = v y := by
    rw [FinitePlace.coe_apply, FinitePlace.coe_apply]
    exact AbsoluteValue.map_neg _ y
  have hle : v (1 + y) ≤ 1 :=
    (FinitePlace.add_le v 1 y).trans (by rw [h1]; exact max_le le_rfl hy.le)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h2 := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, h1, hn] at h2
  exact absurd (h2.trans_lt (max_lt hlt hy)) (lt_irrefl 1)

private theorem exists_subset_shift_of_norm_le (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F)
    (N : ℕ+) {n : ℕ} (y : Fin n → F) (hy : ∀ i, w.norm (y i) ≤ w.bound N) (hy0 : ∀ i, y i ≠ 0) :
    ∃ S : Finset (Fin n), (∀ i, (if i ∈ S then 1 + y i else y i) ≠ 0) ∧
      ∑ i, Real.log (w.norm (if i ∈ S then 1 + y i else y i)) +
        local_height_1 w (fun i => if i ∈ S then 1 + y i else y i) ≤ (n + 1) * Real.log (w.bound N) := by
  have hB := log_bound_nonneg hL w N
  by_cases hc : ∃ v : FinitePlace F, w = Sum.inr v ∧ w.bound N = 1
  · obtain ⟨v, rfl, hb1⟩ := hc
    set S : Finset (Fin n) := Finset.univ.filter fun i => v (y i) < 1 with hS
    have bounded_field_representation_one : ∀ i, v (if i ∈ S then 1 + y i else y i) = 1 := by
      intro i
      by_cases hi : v (y i) < 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa [hS] using hi))]
        exact finite_place_one_add_eq_one_1 v hi
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [hS] using hi))]
        have h := hy i
        rw [hb1] at h
        exact le_antisymm h (not_lt.1 hi)
    refine ⟨S, fun i => FinitePlace.pos_iff.1 (by rw [bounded_field_representation_one i]; exact one_pos), ?_⟩
    have hch : local_height_1 (Sum.inr v : Place_1 F) (fun i => if i ∈ S then 1 + y i else y i) = 0 := by
      unfold local_height_1
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_exists.2 fun i h => h (bounded_field_representation_one i)))]
    have hsum :
        ∑ i, Real.log (Place_1.norm (Sum.inr v : Place_1 F) (if i ∈ S then 1 + y i else y i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [show Place_1.norm (Sum.inr v : Place_1 F) _ = v _ from rfl, bounded_field_representation_one i, Real.log_one]
    rw [hsum, hch]
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hB
    linarith
  · refine ⟨∅, fun i => by simpa using hy0 i, ?_⟩
    simp only [Finset.notMem_empty, ↓reduceIte]
    have hsum : ∑ i, Real.log (w.norm (y i)) ≤ n * Real.log (w.bound N) := by
      calc ∑ i, Real.log (w.norm (y i)) ≤ ∑ _i : Fin n, Real.log (w.bound N) :=
            Finset.sum_le_sum fun i _ => Real.log_le_log (place_norm_positive hL w (hy0 i)) (hy i)
        _ = n * Real.log (w.bound N) := by simp
    have hch : local_height_1 w (fun i => y i) ≤ Real.log (w.bound N) := by
      by_cases hb1 : w.bound N = 1
      · rcases w with v | v
        · unfold local_height_1
          split_ifs
          · exact hB
          · exact hB
        · exact absurd ⟨v, rfl, hb1⟩ hc
      · exact (local_height_le_log_residue_norm hL w _).trans (((hL F).2.1 w N 1).2.2.2 hb1)
    linarith

private theorem derivation_jacobian_mul_prod {K : Type} [Field K] [CharZero K] {n : ℕ}
    (D : Fin n → Derivation ℚ K K) (u : Fin n → K) (hu : ∀ i, u i ≠ 0) :
    der_108 D u * ∏ i, u i = exists_section_derivative_matrix D u := by
  have hj : exists_section_derivative_matrix D u = (Matrix.of fun a i => D a (u i)).det := by
    rw [exists_section_derivative_matrix, ← Matrix.det_transpose]
    rfl
  have h : (Matrix.of fun a i => D a (u i)) = Matrix.of fun a i => u i * (D a (u i) / u i) := by
    ext a i
    simp [mul_div_cancel₀ _ (hu i)]
  have h' := Matrix.det_mul_row u (Matrix.of fun a i => D a (u i) / u i)
  simp only [Matrix.of_apply] at h'
  rw [hj, h, h', der_108, mul_comm]

private theorem genus_bound_ge_thousand_mul_previous (a k : ℕ) : 1000 * submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a (k + 1) := by
  rw [genus_bound_of_span_succ]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem arithmetic_scale_conditions_of_le {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.ArithmeticScaleConditions a X L k) (h_ne_zero_72 : a ≤ L') (hle : L' + submodule_dimension_bound_of_span a k' ≤ L + submodule_dimension_bound_of_span a k) :
    𝒢.ArithmeticScaleConditions a X L' k' :=
  ⟨h.1, h_ne_zero_72, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (projective_point_field_condition_mono_1 (by have := h.2.2.1; omega) le_rfl (polynomial_size_bounds_mono_2 hle) hs)⟩

section CommonModulusApproximation_1
variable (hR : absolute_value_integral_condition) {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) {a L : ℕ}
include hR

private theorem equivariant_domain_map_mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) {f : 𝒢.K} (hf : 𝒢.EquivariantDomainMap 2 L₁ f) :
    𝒢.EquivariantDomainMap 2 L₂ f :=
  (hR F 𝒢 0 2 L₁).1 2 L₂ f (by norm_num) le_rfl h hf

private theorem equivariant_domain_map_derivative (h_le_2285 : 𝒢.ArithmeticScaleConditions a 2 L 3) {f : 𝒢.K} (hf : 𝒢.EquivariantDomainMap 2 L f)
    (k : Fin 𝒢.s) : 𝒢.EquivariantDomainMap 2 (L + submodule_dimension_bound_of_span a 2) (𝒢.D k f) :=
  (hR F 𝒢 a 2 L).2.2.2.2.2.1 f (𝒢.D k) (𝒢.arithmetic_scale_of_bound_le (by norm_num) h_le_2285) hf
    fun i => ((hR F 𝒢 a 2 L).2.1 le_rfl).1.2 k i

private theorem equivariant_domain_map_mul (hsa : 𝒢.s ≤ a) (ha : 0 < a) (h_ne_zero_72 : a ≤ L) {f g : 𝒢.K}
    (hf : 𝒢.EquivariantDomainMap 2 L f) (hg : 𝒢.EquivariantDomainMap 2 L g) : 𝒢.EquivariantDomainMap 2 (L + submodule_dimension_bound_of_span a 1) (f * g) :=
  domain_mul 𝒢 (hR F 𝒢 a 2 L).2.2.2.1 hsa ha h_ne_zero_72 le_rfl hf hg

omit hR in
private theorem equivariant_translation (h_loc_3778 : polynomial_family_hypothesis_2) (h_le_2285 : 𝒢.ArithmeticScaleConditions a 2 L 3)
    (M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K) (hM : ∀ i j, 𝒢.EquivariantDomainMap 2 (L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1) (M i j)) :
    𝒢.EquivariantDomainMap 2 (L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2) M.det := by
  have c2 : 1000 * submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 3 := genus_bound_ge_thousand_mul_previous a 2
  have c1 : 1000 * submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 2 := genus_bound_ge_thousand_mul_previous a 1
  have h_ne_zero_72 := h_le_2285.2.1
  have h := h_loc_3778 F 𝒢 a 2 (L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1) (arithmetic_scale_conditions_of_le h_le_2285 (by omega) (by omega))
  exact (h.2.1 (Fin 𝒢.s) M (by simpa using h_le_2285.1) hM).1

private theorem equivariant_derivation_jacobian (h_loc_3778 : polynomial_family_hypothesis_2) (h_le_2285 : 𝒢.ArithmeticScaleConditions a 2 L 3) (ha : 0 < a)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.EquivariantDomainMap 2 L (u i)) :
    𝒢.EquivariantDomainMap 2 (L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2) (der_108 𝒢.D u) := by
  have hc := genus_bound_pos a 2
  have h_ne_zero_72 := h_le_2285.2.1
  have h := equivariant_translation 𝒢 h_loc_3778 h_le_2285 (Matrix.of fun k i => 𝒢.D k (u i) / u i) fun k i => by
    have hinv := ((hR F 𝒢 a 2 L).2.2.2.2.1 (u i) (𝒢.arithmetic_scale_of_bound_le (by norm_num) h_le_2285) (hu i)).2
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact equivariant_domain_map_mul hR 𝒢 h_le_2285.1 ha (by omega) (equivariant_domain_map_derivative hR 𝒢 h_le_2285 (hu i) k)
      (equivariant_domain_map_mono hR 𝒢 (by omega) hinv)
  exact h

private theorem section_derivative_genus_bound (h_loc_3778 : polynomial_family_hypothesis_2) (h_le_2285 : 𝒢.ArithmeticScaleConditions a 2 L 3)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.EquivariantDomainMap 2 L (u i)) :
    𝒢.EquivariantDomainMap 2 (L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2) (exists_section_derivative_matrix 𝒢.D u) := by
  have h := equivariant_translation 𝒢 h_loc_3778 h_le_2285 (Matrix.of fun i k => 𝒢.D k (u i)) fun i k =>
    equivariant_domain_map_mono hR 𝒢 (by omega) (equivariant_domain_map_derivative hR 𝒢 h_le_2285 (hu i) k)
  exact h

end CommonModulusApproximation_1

end log_height_of_extension_laws

open log_height_of_extension_laws in
theorem polynomial_absolute_value_2 : log_height_of_extension_laws := by
  intro hPL hR h_loc_3778 h_le_7061 F _ _ 𝒢 a L s t b w N h_le_2285 ht hb hlo_166
  dsimp only
  unfold Germ.local_germ_bound
  have hsa : 𝒢.s ≤ a := h_le_2285.1
  have h_ne_zero_72 : a ≤ L := h_le_2285.2.1
  have c1 : 1000 * submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 2 := genus_bound_ge_thousand_mul_previous a 1
  have c2 : 1000 * submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 3 := genus_bound_ge_thousand_mul_previous a 2
  have curve_point_vanishing_of_fiber_hypotheses : 1000 * submodule_dimension_bound_of_span a 3 ≤ submodule_dimension_bound_of_span a 4 := genus_bound_ge_thousand_mul_previous a 3
  have integer_ring_criterion_of_saturation : 1000 * submodule_dimension_bound_of_span a 4 ≤ submodule_dimension_bound_of_span a 5 := genus_bound_ge_thousand_mul_previous a 4
  have c0 := genus_bound_pos a 1
  have hc0 : submodule_dimension_bound_of_span a 0 = 1 := by simp [submodule_dimension_bound_of_span]
  have h_loc_16697 : 𝒢.ArithmeticScaleConditions a 2 (L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1) 0 :=
    arithmetic_scale_conditions_of_le h_le_2285 (by omega) (by omega)
  have h_le_3117 := log_local_height_bound_mono hPL w N (polynomial_size_bounds_mono_2
    (show L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 4 ≤ L + submodule_dimension_bound_of_span a 5 by omega))
  have hN' : Real.log (w.bound (N ^ (𝒢.s + 1) * local_log_height N (size (L + submodule_dimension_bound_of_span a 5)))) =
      (𝒢.s + 1) * Real.log (w.bound N) + Real.log (w.bound (local_log_height N (size (L + submodule_dimension_bound_of_span a 5)))) := by
    rw [log_bound_mul_1 hPL w, log_bound_pow hPL w]
    push_cast
    ring
  have hB := log_bound_nonneg hPL w N
  have hB' := mul_nonneg (by positivity : (0 : ℝ) ≤ 𝒢.s + 1) hB
  have hΛ := one_le_coeff_bound hPL w
    (local_log_height N (size (L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 4)))
  have htT : ∀ j, 𝒢.EquivariantDomainMap 2 (L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1) (t j) :=
    fun j => equivariant_domain_map_mono hR 𝒢 (by omega) (ht j)
  have h_loc_5200 : b ∈ 𝒢.z.A := hb.1
  have htA : ∀ j, t j ∈ 𝒢.z.A := fun j => (ht j).1
  have level_ne_one := (hPL F).1 w
  have h_loc_12976 : w.norm 0 = 0 := ((level_ne_one 0 0).2.2.2.1).2 rfl
  refine ⟨fun Φ hΦ h_loc_18314 h_mem_2406 h_arg_9890 => ?_, fun h_loc_18314 hO => ?_⟩
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at h_loc_18314
      omega
    have : Fintype Φ := hΦ.fintype
    have hcard : card (Fin s) + card (Fin 𝒢.s → Φ) ≤ a := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Set.toFinset_card,
        ← Set.ncard_eq_toFinset_card']
      exact h_loc_18314
    have hsize : ∀ j : Fin 𝒢.s → Φ, 𝒢.EquivariantDomainMap 2 (L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1)
        (b * der_108 𝒢.D fun i => (j i : 𝒢.K)) := fun j =>
      equivariant_domain_map_mul hR 𝒢 hsa ha (by omega) (equivariant_domain_map_mono hR 𝒢 (by omega) hb)
        (equivariant_derivation_jacobian hR 𝒢 h_loc_3778 h_le_2285 ha fun i => h_mem_2406 _ (j i).2)
    obtain ⟨j, hj0, hj⟩ := h_le_7061 F (Fin s) (Fin 𝒢.s → Φ) 𝒢 a _ t
      (fun j => b * der_108 𝒢.D fun i => (j i : 𝒢.K)) h_loc_16697 hcard htT hsize
      (fun O hO => by
        obtain ⟨u, hu, h1⟩ := h_arg_9890 O hO
        exact ⟨fun i => ⟨u i, hu i⟩, h1⟩) w N hlo_166
    set u : Fin 𝒢.s → 𝒢.K := fun i => (j i : 𝒢.K) with hu
    have hme_112 : der_108 𝒢.D u ∈ 𝒢.z.A := (equivariant_derivation_jacobian hR 𝒢 h_loc_3778 h_le_2285 ha fun i => h_mem_2406 _ (j i).2).1
    have h_loc_16021 : der_108 𝒢.D u ≠ 0 := right_ne_zero_of_mul hj0
    rw [residue_congr_mul 𝒢.z h_loc_5200 hme_112, (level_ne_one _ _).1] at hj
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val (der_108 𝒢.D u)) := by
      by_contra h
      push Not at h
      exact absurd (hj.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have analytic_polynomial_condition_of_special_linear : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (level_ne_one _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have h_lt_781 : 0 < w.norm (𝒢.z.val (der_108 𝒢.D u)) := lt_of_le_of_ne (level_ne_one _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have exh_100 := Real.log_le_log one_pos hj
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul analytic_polynomial_condition_of_special_linear.ne' h_lt_781.ne']
      at exh_100
    refine ⟨u, fun i => (j i).2, h_loc_16021, ?_⟩
    have hch := local_height_le_log_residue_norm hPL w (𝒢.z.val ∘ u)
    rw [hN']
    linarith
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at h_loc_18314
      omega
    have hcard : card (Fin s) + card (Fin 𝒢.s → Fin s) ≤ a := by
      simpa [Fintype.card_fun, Fintype.card_fin] using h_loc_18314
    obtain ⟨I, hI0, hI⟩ := h_le_7061 F (Fin s) (Fin 𝒢.s → Fin s) 𝒢 a _ t
      (fun I => b * exists_section_derivative_matrix 𝒢.D (t ∘ I)) h_loc_16697 hcard htT
      (fun I => equivariant_domain_map_mul hR 𝒢 hsa ha (by omega) (equivariant_domain_map_mono hR 𝒢 (by omega) hb)
        (section_derivative_genus_bound hR 𝒢 h_loc_3778 h_le_2285 fun i => ht (I i))) hO w N hlo_166
    set J := exists_section_derivative_matrix 𝒢.D (t ∘ I) with blo_104
    have hme_112 : J ∈ 𝒢.z.A := (section_derivative_genus_bound hR 𝒢 h_loc_3778 h_le_2285 fun i => ht (I i)).1
    have h_loc_16021 : J ≠ 0 := right_ne_zero_of_mul hI0
    have exc_101 : ∀ i, t (I i) ≠ 0 := fun i h0 => h_loc_16021 (by
      rw [blo_104, exists_section_derivative_matrix]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun k => by simp [h0])
    rw [residue_congr_mul 𝒢.z h_loc_5200 hme_112, (level_ne_one _ _).1] at hI
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val J) := by
      by_contra h
      push Not at h
      exact absurd (hI.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have analytic_polynomial_condition_of_special_linear : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (level_ne_one _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have h_lt_781 : 0 < w.norm (𝒢.z.val J) := lt_of_le_of_ne (level_ne_one _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have exh_100 := Real.log_le_log one_pos hI
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul analytic_polynomial_condition_of_special_linear.ne' h_lt_781.ne']
      at exh_100
    have hzJ : 𝒢.z.val J ≠ 0 := fun h => by rw [h, h_loc_12976] at h_lt_781; exact lt_irrefl _ h_lt_781
    have h_mem_2048 : der_108 𝒢.D (t ∘ I) ∈ 𝒢.z.A :=
      (equivariant_derivation_jacobian hR 𝒢 h_loc_3778 h_le_2285 ha fun i => ht (I i)).1
    have hy0 : ∀ i, 𝒢.z.val (t (I i)) ≠ 0 := by
      have height_bound_prod : 𝒢.z.val J = 𝒢.z.val (der_108 𝒢.D (t ∘ I)) * ∏ i, 𝒢.z.val (t (I i)) := by
        rw [blo_104, ← derivation_jacobian_mul_prod 𝒢.D (t ∘ I) exc_101,
          residue_congr_mul 𝒢.z h_mem_2048 (has_value_at_prod 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).1,
          (has_value_at_prod 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).2]
        rfl
      rw [height_bound_prod] at hzJ
      exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hzJ) i (Finset.mem_univ i)
    obtain ⟨S, hS0, h_loc_2605⟩ := exists_subset_shift_of_norm_le hPL w N (fun i => 𝒢.z.val (t (I i)))
      (fun i => hlo_166 (I i)) hy0
    set u : Fin 𝒢.s → 𝒢.K := fun i => if i ∈ S then 1 + t (I i) else t (I i) with hu
    have h_le_5357 : ∀ i, u i ∈ 𝒢.z.A := fun i => by
      simp only [hu]
      split_ifs
      · exact 𝒢.z.A.add_mem 𝒢.z.A.one_mem (htA _)
      · exact htA _
    have com_102 : 𝒢.z.val ∘ u =
        fun i => if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)) := by
      funext i
      simp only [Function.comp_apply, hu]
      split_ifs
      · rw [has_value_at_add 𝒢.z 𝒢.z.A.one_mem (htA _), val_100]
      · rfl
    have h_loc_3417 : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => by
      have h := congrFun com_102 i
      simp only [Function.comp_apply] at h
      rw [h]
      exact hS0 i
    have hu0 : ∀ i, u i ≠ 0 := fun i h0 => h_loc_3417 i (by rw [h0, place_val_zero])
    have h_loc_2086 : exists_section_derivative_matrix 𝒢.D u = J := by
      rw [blo_104, exists_section_derivative_matrix, exists_section_derivative_matrix]
      congr 1
      ext i k
      simp only [Matrix.of_apply, hu, Function.comp_apply]
      split_ifs <;> simp
    have hlo_102 : der_108 𝒢.D u * ∏ i, u i = J := (derivation_jacobian_mul_prod 𝒢.D u hu0).trans h_loc_2086
    have h_ne_zero_42 : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hu0 i
    have h_le_7367 : der_108 𝒢.D u ∈ 𝒢.z.A := by
      rw [eq_div_of_mul_eq h_ne_zero_42 hlo_102, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      exact 𝒢.z.A.mul_mem hme_112 (𝒢.z.A.prod_mem fun i _ => 𝒢.isLocal _ (h_le_5357 i) (h_loc_3417 i))
    have hle_124 : der_108 𝒢.D u ≠ 0 := fun h0 => h_loc_16021 (by rw [← hlo_102, h0, zero_mul])
    have h_le_771 : 𝒢.z.val J = 𝒢.z.val (der_108 𝒢.D u) * ∏ i, 𝒢.z.val (u i) := by
      rw [← hlo_102, residue_congr_mul 𝒢.z h_le_7367 (has_value_at_prod 𝒢.z Finset.univ _ fun i _ => h_le_5357 i).1,
        (has_value_at_prod 𝒢.z Finset.univ _ fun i _ => h_le_5357 i).2]
    have h_le_1280 : 𝒢.z.val (der_108 𝒢.D u) ≠ 0 := fun h => hzJ (by rw [h_le_771, h, zero_mul])
    have h_mem_733 : Real.log (w.norm (𝒢.z.val J)) = Real.log (w.norm (𝒢.z.val (der_108 𝒢.D u))) +
        ∑ i, Real.log (w.norm (𝒢.z.val (u i))) := by
      rw [h_le_771, (level_ne_one _ _).1, norm_prod_1 hPL w, Real.log_mul (place_norm_positive hPL w h_le_1280).ne'
        (Finset.prod_ne_zero_iff.2 fun i _ => (place_norm_positive hPL w (h_loc_3417 i)).ne'),
        Real.log_prod fun i _ => (place_norm_positive hPL w (h_loc_3417 i)).ne']
    have hsum : ∑ i, Real.log (w.norm (𝒢.z.val (u i))) =
        ∑ i, Real.log (w.norm (if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)))) :=
      Finset.sum_congr rfl fun i _ => by rw [← Function.comp_apply (f := 𝒢.z.val), com_102]
    refine ⟨u, fun i => ?_, hle_124, ?_⟩
    · simp only [hu]
      split_ifs
      · exact Or.inr ⟨I i, rfl⟩
      · exact Or.inl ⟨I i, rfl⟩
    · rw [com_102, hN']
      linarith

end w_arith.V.number_field_polynomial_2
