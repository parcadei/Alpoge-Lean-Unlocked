module
public import P.NumberFieldValuationHypothesis_M82260
public import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial HomogeneousCoefficientSystem

namespace nonzero_scale_reduction
variable (S : SmoothHomogeneousPresentation) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

abbrev projective_family_bound (S : SmoothHomogeneousPresentation) : Type :=
  (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) × MvPolynomial (Fin (S.r + 1)) S.k

def field_point_compatibility_1 (n : ℤ) (Φ : Set (projective_family_bound S)) : Prop :=
  ∀ (M : Type) [Field M] [Algebra S.k M] (p : S.G.FieldValuedPoint M) (x : Fin (S.r + 1) → M), p.BaseChangeCompatibility x →
    (∃ φ ∈ Φ, aeval x φ.2 ≠ 0) ∧ ∀ φ ∈ Φ, aeval x φ.2 ≠ 0 → (n • p).BaseChangeCompatibility fun l => aeval x (φ.1 l)

def combine_projective_families (Φ Ψ : Set (projective_family_bound S)) : Set (projective_family_bound S) :=
  {χ | ∃ φ ∈ Φ, ∃ ψ ∈ Ψ, ∃ j l, χ = (fun l' => bind₁ (Sum.elim φ.1 ψ.1) (S.G.law j l'),
    φ.2 * ψ.2 * bind₁ (Sum.elim φ.1 ψ.1) (S.G.law j l))}

private theorem aeval_bind_sum_elim {M : Type} [Field M] [Algebra S.k M] (x : Fin (S.r + 1) → M)
    (f g : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) (q : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    aeval x (bind₁ (Sum.elim f g) q) = aeval (Sum.elim (fun l => aeval x (f l)) fun l => aeval x (g l)) q := by
  have h : (fun i => aeval x (Sum.elim f g i)) = Sum.elim (fun l => aeval x (f l)) fun l => aeval x (g l) := by
    funext i
    cases i <;> rfl
  rw [aeval_bind₁, h]

theorem polynomial_condition_degree_sub {n m : ℤ} {Φ Ψ : Set (projective_family_bound S)} (hΦ : field_point_compatibility_1 S n Φ) (hΨ : field_point_compatibility_1 S m Ψ) :
    field_point_compatibility_1 S (n - m) (combine_projective_families S Φ Ψ) := by
  intro M _ _ p x hx
  obtain ⟨⟨φ, hφ, h_le_170⟩, h_loc_13548⟩ := hΦ M p x hx
  obtain ⟨⟨ψ, hψ, h_ne_zero_999⟩, h_mem_2389⟩ := hΨ M p x hx
  refine ⟨?_, ?_⟩
  · obtain ⟨j, l, hjl⟩ := S.G.complete M _ _ _ _ (h_loc_13548 φ hφ h_le_170) (h_mem_2389 ψ hψ h_ne_zero_999)
    refine ⟨_, ⟨φ, hφ, ψ, hψ, j, l, rfl⟩, ?_⟩
    simp only [map_mul, aeval_bind_sum_elim]
    exact mul_ne_zero (mul_ne_zero h_le_170 h_ne_zero_999) hjl
  · rintro _ ⟨φ', hφ', ψ', hψ', j, l, rfl⟩ h0
    simp only [map_mul, aeval_bind_sum_elim] at h0
    have h1 := S.G.sound M _ _ _ _ (h_loc_13548 φ' hφ' (left_ne_zero_of_mul (left_ne_zero_of_mul h0)))
      (h_mem_2389 ψ' hψ' (right_ne_zero_of_mul (left_ne_zero_of_mul h0))) j l (right_ne_zero_of_mul h0)
    simp only [sub_zsmul, ← sub_eq_add_neg, aeval_bind_sum_elim]
    exact h1

theorem identity_family_degree_one : field_point_compatibility_1 S 1 {((fun l => X l), 1)} := by
  intro M _ _ p x hx
  refine ⟨⟨_, rfl, by simp⟩, ?_⟩
  rintro _ rfl -
  simpa using hx

theorem exists_family_of_int_degree (n : ℤ) : ∃ Φ, field_point_compatibility_1 S n Φ := by
  have h1 := identity_family_degree_one S
  have h0 := polynomial_condition_degree_sub S h1 h1
  rw [sub_self] at h0
  have hm := polynomial_condition_degree_sub S h0 h1
  rw [zero_sub] at hm
  induction n using Int.induction_on with
  | zero => exact ⟨_, h0⟩
  | succ i ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    have h := polynomial_condition_degree_sub S hΦ hm
    rw [sub_neg_eq_add] at h
    exact ⟨_, h⟩
  | pred i ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    exact ⟨_, polynomial_condition_degree_sub S hΦ h1⟩

private theorem homogeneous_eval_of_compatible_points {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.FieldValuedPoint M}
    {x y : Fin (S.r + 1) → M} (hx : P.BaseChangeCompatibility x) (hy : P.BaseChangeCompatibility y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.exists_nonzero_smul_of_common_image hy
  rw [intermediate_field_condition_108.aeval_smul_of_is_homogeneous hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem aeval_eq_zero_of_chart_vanishing {A : Set (S.G.FieldValuedPoint S.E)} {P : S.G.FieldValuedPoint K} (hA : S.point_specialization_condition A P)
    {ξ : Fin (S.r + 1) → K} {b : Fin (S.r + 1)} (hξ : P.BaseChangeCompatibility ξ) (hb : ξ b = 1) (Q : MvPolynomial (Fin (S.r + 1)) S.E)
    (hQ : ∀ p ∈ A, ∀ x, p.BaseChangeCompatibility x → x b = 1 → aeval x Q = 0) : aeval ξ Q = 0 := by
  obtain ⟨q, hq, exi_115⟩ := exists_homogenization_of_total_degree_le Q b Q.totalDegree le_rfl
  have h_loc_24861 := (isHomogeneous_X S.E b).mul hq
  have h := hA _ _ h_loc_24861 fun p hp => by
    by_cases h0 : p.1.rep b = 0
    · simp [h0]
    · have hx := (FieldValuedPoint.base_change_compatible_rep p).smul (inv_ne_zero h0)
      have hxb : ((p.1.rep b)⁻¹ • p.1.rep) b = 1 := by simp [h0]
      rw [homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep p) hx h_loc_24861, map_mul, exi_115 S.E _ hxb, hQ p hp _ hx hxb, mul_zero]
  rw [homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep P) hξ h_loc_24861, map_mul, exi_115 K ξ hb, aeval_X, hb, one_mul] at h
  exact h

theorem specialization_zsmul {A : Set (S.G.FieldValuedPoint S.E)} {P : S.G.FieldValuedPoint K} (hA : S.point_specialization_condition A P) (n : ℤ) :
    S.point_specialization_condition ((n • ·) '' A) (n • P) := by
  intro q e hq h_mem_816
  obtain ⟨Φ, hΦ⟩ := exists_family_of_int_degree S n
  obtain ⟨o, ξ, ho, hξ⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous P
  obtain ⟨⟨φ, hφ, h_le_170⟩, h_arg_7155⟩ := hΦ K P ξ hξ
  set Q : MvPolynomial (Fin (S.r + 1)) S.E :=
    map (algebraMap S.k S.E) φ.2 * bind₁ (fun l => map (algebraMap S.k S.E) (φ.1 l)) q with hQ
  have h_loc_8246 : ∀ {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (x : Fin (S.r + 1) → M), aeval x Q = aeval x φ.2 * aeval (fun l => aeval x (φ.1 l)) q := by
    intro M _ _ _ _ x
    simp only [hQ, map_mul, aeval_map_algebraMap, aeval_bind₁]
  have h0 : aeval ξ Q = 0 := aeval_eq_zero_of_chart_vanishing S hA hξ ho.2.1 Q fun p hp x hx _ => by
    rw [h_loc_8246]
    by_cases hg : aeval x φ.2 = 0
    · rw [hg, zero_mul]
    · have hnp := (hΦ S.E p x hx).2 φ hφ hg
      rw [(homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep _) hnp hq).1 (h_mem_816 _ ⟨p, hp, rfl⟩), mul_zero]
  rw [h_loc_8246, mul_eq_zero, or_iff_right h_le_170] at h0
  exact (homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep _) (h_arg_7155 φ hφ h_le_170) hq).2 h0

private theorem exists_specialization_subgroup {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] {P : S.G.FieldValuedPoint K} {p : S.G.FieldValuedPoint L} (h : P.Specialises_1 S.E p) :
    ∃ J : AddSubgroup (S.G.FieldValuedPoint K × S.G.FieldValuedPoint L), (P, p) ∈ J ∧ (∀ c, (S.const K c, S.const L c) ∈ J) ∧
      ∀ Q q, (Q, q) ∈ J → Q.Specialises_1 S.E q := by
  obtain ⟨b, ξ, x, h_loc_17812, hpx, -, -, hs⟩ := h.exists_siegel_combination_matrix S.homogeneous
  obtain ⟨φ, hφ⟩ := intermediate_field_condition_108.exists_range_hom (E := S.E) ξ x hs
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨J, blo_104, hc⟩ := S.exists_joint_measure_of_steps A.val Subtype.val_injective φ
  refine ⟨J, (blo_104 P p).2 ⟨fun l => ⟨ξ l, X l, aeval_X ξ l⟩, h_loc_17812, ?_⟩, hc, fun Q q hQ => ?_⟩
  · convert hpx using 1
    funext l
    exact hφ l
  · obtain ⟨z, h1, h2⟩ := (blo_104 Q q).1 hQ
    exact FieldValuedPoint.point_specialization_of_base_change A.val Subtype.val_injective φ z h1 h2

theorem specialises_add_const {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    {P : S.G.FieldValuedPoint K} {p : S.G.FieldValuedPoint L} (h : P.Specialises_1 S.E p) (c : S.G.FieldValuedPoint S.E) :
    (P + S.const K c).Specialises_1 S.E (p + S.const L c) := by
  obtain ⟨J, hP, hc, blo_104⟩ := exists_specialization_subgroup S h
  exact blo_104 _ _ (J.add_mem hP (hc c))

theorem const_self_1 (c : S.G.FieldValuedPoint S.E) : S.const S.E c = c :=
  (S.G.base_change_compatibility_map S.homogeneous _ (FieldValuedPoint.base_change_compatible_rep c)).ext (by simpa using FieldValuedPoint.base_change_compatible_rep c)

theorem point_subgroup_inclusion {P : S.G.FieldValuedPoint K} (hP : S.projective_polynomial_condition P) {S₀ : AddSubgroup (S.G.FieldValuedPoint S.E)}
    (h_loc_5334 : S₀ ≤ S.point_subgroup P) (height_ratio_le : add_subgroup_condition S₀) {R : ℕ} (hR : R ≠ 0) : S₀ ≤ S.point_subgroup (R • P) := by
  intro s hs
  obtain ⟨s', hs', rfl⟩ := height_ratio_le R hR s hs
  obtain ⟨τ, hτ⟩ := SmoothHomogeneousPresentation.projective_polynomial_condition.exists_translation_action S hP
  rw [S.mem_point_subgroup_iff]
  intro p hp
  set b : S.point_subgroup P := ⟨s', h_loc_5334 hs'⟩
  have hb : (b : S.G.FieldValuedPoint S.E) = s' := rfl
  have is_unit_of_matrix_base_change : S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) (R • P) =
      R • P + S.const K (R • s') := by
    rw [map_nsmul, hτ, hb, nsmul_add, ← map_nsmul]
  rw [← S.witt_polynomials_map_invariant (τ (.ofAdd b) : K →ₐ[S.E] K) (R • P), is_unit_of_matrix_base_change]
  have h := specialises_add_const S (P := R • P) (p := p) hp (R • s')
  rwa [const_self_1] at h

theorem point_derivation_coordinate_nsmul (D : Derivation S.E K K) (P : S.G.FieldValuedPoint K) (n : ℕ) :
    S.point_derivation_coordinate D (n • P) = n • S.point_derivation_coordinate D P := by
  funext a
  simp only [SmoothHomogeneousPresentation.point_derivation_coordinate, map_nsmul, Pi.smul_apply]

end nonzero_scale_reduction

open nonzero_scale_reduction in
theorem reduce_nonzero_scale : nonzero_scale_reduction := by
  intro h1 R hR S K _ _ _ _ P hP S₀ h_loc_5334 height_ratio_le F hF T A hA hx
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  obtain ⟨K₀, P₀, hP₀, is_unit_of_matrix_base_change⟩ := S.exists_field_of_definition (R • P)
  have hloc : S.binary_witt_polynomials P₀ = S.binary_witt_polynomials (R • P) := by rw [← is_unit_of_matrix_base_change, S.witt_polynomials_map_invariant]
  have hstab : S.point_subgroup P₀ = S.point_subgroup (R • P) := by
    unfold SmoothHomogeneousPresentation.point_subgroup
    rw [hloc]
  have hspec : (R • P).Specialises_1 S.E P₀ := by
    rw [← is_unit_of_matrix_base_change]
    exact FieldValuedPoint.point_specialization_of_base_change K₀.val K₀.val.toRingHom.injective (AlgHom.id S.E K₀) P₀.1.rep
      (S.G.base_change_compatibility_map S.homogeneous _ (FieldValuedPoint.base_change_compatible_rep P₀)) (FieldValuedPoint.base_change_compatible_rep P₀)
  have h_loc_17519 : S.point_set_relation P₀ ((R • ·) '' A) := by
    refine ⟨?_, fun q e hq h_mem_816 => hspec q e hq ?_⟩
    · rintro _ ⟨x, hxA, rfl⟩
      show R • x ∈ S.binary_witt_polynomials P₀
      rw [hloc]
      have h := S.specializes_zsmul (P := P) (p := x) (hA.1 hxA) R
      have h' : (R • P).Specialises_1 S.E (R • x) := by simpa only [natCast_zsmul] using h
      exact h'
    · have h := specialization_zsmul S hA.2 R
      simp only [natCast_zsmul] at h
      exact h q e hq h_mem_816
  have h_loc_3500 := h1 S K₀ P₀ hP₀ S₀ (by rw [hstab]; exact point_subgroup_inclusion S hP h_loc_5334 height_ratio_le hR) height_ratio_le F hF T _ h_loc_17519
    (by
      rintro _ ⟨x, hxA, rfl⟩
      refine ⟨fun τ hτ => ?_, fun O hO => ?_⟩
      · rw [one_smul]
        exact (hx x hxA).1 τ hτ
      · rw [one_smul]
        exact (hx x hxA).2 O hO)
  intro lam homogeneous_pred D
  have hlo_118 : (R : K) ≠ 0 := Nat.cast_ne_zero.2 hR
  have h_loc_16334 : ∀ v : Fin S.ω.g → S.E,
      (∃ D₀ : Derivation S.E K₀ K₀, S.point_derivation_coordinate D₀ P₀ = fun a => algebraMap S.E K₀ (v a)) → ∑ a, lam a * v a = 0 := by
    rintro v wed_100
    obtain ⟨D₁, h_le_6526⟩ := (S.homogeneous_eval_iff_derivation K₀.val P₀ v).2 wed_100
    rw [is_unit_of_matrix_base_change, point_derivation_coordinate_nsmul] at h_le_6526
    have hv' := homogeneous_pred (fun a => v a / R) ⟨D₁, funext fun a => by
      have h := congrFun h_le_6526 a
      simp only [Pi.smul_apply, nsmul_eq_mul] at h
      show S.point_derivation_coordinate D₁ P a = algebraMap S.E K (v a / R)
      rw [map_div₀, map_natCast, eq_div_iff hlo_118, ← h, mul_comm]⟩
    have h_loc_22411 : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 hR
    simp only [mul_div_assoc', ← Finset.sum_div, div_eq_zero_iff, h_loc_22411, or_false] at hv'
    exact hv'
  have hD := h_loc_3500 lam h_loc_16334
  have key : ∀ v ∈ Submodule.span K
      (Set.range fun (D₀ : Derivation S.E K₀ K₀) (_ : Unit) a => K₀.val (S.point_derivation_coordinate D₀ P₀ a)),
      ∑ a, lam a • v () a = 0 := by
    intro v wed_100
    induction wed_100 using Submodule.span_induction with
    | mem v wed_100 =>
      obtain ⟨D₀, rfl⟩ := wed_100
      have h := congrArg K₀.val (hD D₀)
      simp only [Algebra.smul_def, map_sum, map_mul, AlgHom.commutes, map_zero] at h ⊢
      exact h
    | zero => simp
    | add v w _ _ wed_100 hw => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, wed_100, hw, add_zero]
    | smul c v _ wed_100 =>
      have h : ∑ a, lam a • (c • v) () a = c * ∑ a, lam a • v () a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
        ring
      rw [h, wed_100, mul_zero]
  have hmem := (S.exists_derivation_iff_mem_span K₀.val (fun _ : Unit => P₀) fun _ => S.point_derivation_coordinate D (R • P)).1
    ⟨D, fun _ => by rw [is_unit_of_matrix_base_change]⟩
  have h : ∑ a, lam a • S.point_derivation_coordinate D (R • P) a = 0 := key _ hmem
  have hsplit : ∑ a, lam a • S.point_derivation_coordinate D (R • P) a = (R : K) * ∑ a, lam a • S.point_derivation_coordinate D P a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : S.point_derivation_coordinate D (R • P) a = (R : K) * S.point_derivation_coordinate D P a := by
      rw [point_derivation_coordinate_nsmul, Pi.smul_apply, nsmul_eq_mul]
    rw [h2, Algebra.smul_def, Algebra.smul_def]
    ring
  rw [hsplit] at h
  exact (mul_eq_zero.1 h).resolve_left hlo_118

end Corollaries_1.LogCotangent_1
