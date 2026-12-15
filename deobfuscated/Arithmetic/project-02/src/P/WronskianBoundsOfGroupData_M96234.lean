import P.CurveValuationCondition_M52777
import P.EvalWeightedHomogeneousScale_M24311

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.UniformTestBounds

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurve_1 IsLocalRing

theorem le (s : valuation_index_of_ramification_bound) {F : Type} [Field F] [NumberField F] {C : SmoothCurve_1 F} {h : ℝ} (H : number_field_height_threshold C h) :
    height_threshold_condition C h := fun E _ _ _ C' p S n hp hS =>
  H E C' p S n hp fun l hl => s E C' _ _ (ConePolynomialSystem.dedekind_scheme_property.valuation_subring_ne_top _) (hS l hl)

theorem eventually_plane_integral_estimate (s : valuation_index_of_ramification_bound) (h : valuation_coefficient_bound) : dedekind_norm_condition_20 :=
  fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => le s (h F C S N c d e f)

theorem OverField_1 (s : valuation_index_of_ramification_bound) (h : Szpiro_1) : smooth_curve_height_threshold :=
  fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => le s (h F C S N c d e f)

theorem wronskian_bounds_of_group_data (s : valuation_index_of_ramification_bound) (h : ideal_norm_condition_2) : curve_height_threshold_with_discriminant :=
  fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => le s (h F C S N c d e f)

theorem uniform_bound_of_projective_generators_1 {F : Type} [Field F] {C : SmoothCurve_1 F} {O : ValuationSubring F} {m : ℕ} (hm : 0 < m)
    (h : curve_valuation_condition_1 C O m) : ∃ ν : ℕ, valuation_threshold_condition C O (ν / m) ∧ valuation_ramification_bound C O (ν * m) := by
  classical
  obtain ⟨ν, 𝒳, _, t, i, U, ω, c, hM, hA, h⟩ := h
  let p (n : ℕ) : Prop := ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
    (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (closedPoint k))).hom.FormallySmooth) ∧ T.card = n
  have exists_rational_intertwiner_of_weight_vanishing (y z) (hz : z ∈ U y) : differential_order_condition t (U y) (c y • ω) z (if (t.stalkMap z).hom.FormallySmooth then 1 else m) := by
    split_ifs with h'
    exacts [.inl rfl, ((h y).2.2 z hz).2 h']
  obtain ⟨k, _, o, T, hT, e⟩ : p (Nat.findGreatest p ν) :=
    Nat.findGreatest_spec ν.zero_le ⟨F, _, spec O.subtype, ∅, by simp, rfl⟩
  refine ⟨Nat.findGreatest p ν, ⟨ν, 𝒳, _, t, i, _, hM, fun z => by split_ifs <;> omega,
    fun y => ⟨_, _, (h y).1, (h y).2.1, exists_rational_intertwiner_of_weight_vanishing y⟩, fun k _ o T hT => ?_⟩, ν, 𝒳, _, t, i, _, U, ω, c, hM,
    fun y => ⟨(h y).1, (h y).2.1, exists_rational_intertwiner_of_weight_vanishing y y (h y).1, fun z hz => ((h y).2.2 z hz).1⟩, hA, k, _, o, T, hT, ?_⟩
  · have h1 : (T : Set (Spec (.of k) ⟶ 𝒳)).encard ≤ ν := (Set.encard_le_encard fun p hp => hT p hp).trans (hM.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at h1
    rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul, mul_one_div]
    gcongr
    exact Nat.le_findGreatest h1 ⟨k, _, o, T, hT, rfl⟩
  · rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, smul_eq_mul, e]

theorem exists_finite_generators_affine_image (s : valuation_index_of_ramification_bound) (h : prime_ideal_height_condition) : finite_curve_family_cover := fun F _ _ g m hg hm =>
  (h F g m hg hm).imp fun _ h => h.imp fun _ h C hC H => h C hC fun l hl =>
    (uniform_bound_of_projective_generators_1 (Nat.pos_of_ne_zero fun e => by simp [e] at hm) (H l hl)).imp fun _ h =>
      ⟨h.1, s F C _ _ (ConePolynomialSystem.dedekind_scheme_property.valuation_subring_ne_top _) h.2⟩

end w_arith.ValuedFieldExtensions_5.UniformTestBounds
