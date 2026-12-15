import P.BifiltrationAndDerivCompatibilityOfOve_M13008

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.polynomial_differentiation_condition_1
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration
open finite_scale_index.SelfAdjointLieProjection (SplitAdicFrameConditions local_condition_of_mem_1 self_adjoint_lie_projection_map_1 differential_transition_mul frobenius_lifts_congruent witt_lift_of_coordinate_congruence bounded_matrix_comparison_of_odd_prime differential_transform_identity SplitInvariantFrame eq_zero_of_mem_all_ideal_powers)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ Λ' : growth_subalgebra.IntegralLieBracketBasis l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : ScaledLaurentMonomialData n m R} {b : ScaledLaurentMonomialData n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : transform_compatible n A}
  {Z Z' : complex_coordinate_condition n A}

variable {U V : RingExtensionWithParameters p W m} {σ : W →+* W}
local notation "mk" => Ideal.Quotient.mk
theorem parameter_lift_mod_ideal (el : polynomial_integrality_principle) (hp : p.Prime) (U : RingExtensionWithParameters p W m) {I : Ideal B} (c : IsAdicComplete I B) (u : (p : B) ∈ I) (w : W →+* B)
    (τ : Fin m → B) (y : U.S →+* B ⧸ I) (h1 : ∀ a, y (U.j a) = mk I (w a)) (h2 : ∀ i, y (U.t i) = mk I (τ i)) :
    ∃! y' : U.S →+* B, (∀ f, mk I (y' f) = y f) ∧ y'.comp U.j = w ∧ ∀ i, y' (U.t i) = τ i :=
  (existsUnique_congr fun _ => and_congr RingHom.ext_iff ⟨fun e => ⟨RingHom.ext fun a => by simpa using RingHom.congr_fun e (.C a),
    fun i => by simpa using RingHom.congr_fun e (.X i)⟩, fun e => MvPolynomial.ringHom_ext
      (fun a => by simpa using RingHom.congr_fun e.1 a) fun i => by simpa using e.2 i⟩).1 (el p _ _ B _ hp U.pad U.exists_unique_adic_variable_lift I c u
    (MvPolynomial.eval₂Hom w τ) y (MvPolynomial.ringHom_ext (by simpa using h1) (by simpa using h2)))
theorem split_invariant_frame_parameters (el : polynomial_integrality_principle) (w : FourierJacobiConditions p W) (U : RingExtensionWithParameters p W m) : SplitInvariantFrame p U.t := fun B _ I c u x τ h => by
  obtain ⟨y, ⟨a, -, d⟩, un⟩ := parameter_lift_mod_ideal el w.1 U c u (x.comp U.j) τ ((mk I).comp x) (fun _ => rfl) fun i =>
    (Ideal.Quotient.eq.2 (h i)).symm
  exact ⟨y, ⟨fun f => Ideal.Quotient.eq.1 (a f), d⟩, fun y' e =>
    un y' ⟨fun f => Ideal.Quotient.eq.2 (e.1 f), eq_of_adic_matrix_bounds u (exists_pow_congruent_mod_prime w) fun f => e.1 _, e.2⟩⟩
theorem exists_frobenius_lift_1 (el : polynomial_integrality_principle) (hp : p.Prime) (U : RingExtensionWithParameters p W m) (affine_lie_morphism_of_torsion_fixed : Lift p σ) (τ : Fin m → U.S) (h : ∀ i, τ i - U.t i ^ p ∈ differential_lie_comparison_reindex p U.S) :
    ∃ φ : U.S →+* U.S, Lift p φ ∧ φ.comp U.j = U.j.comp σ ∧ ∀ i, φ (U.t i) = τ i := by
  obtain ⟨y, e⟩ : ∃ y : U.S →+* U.S ⧸ differential_lie_comparison_reindex p U.S, ∀ f, y f = mk _ (f ^ p) := ⟨⟨⟨⟨fun f => mk _ (f ^ p), by simp⟩, fun a b => by
    simp [mul_pow]⟩, by simp [hp.ne_zero], fun a b => by
      obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp a b
      show mk _ _ = mk _ _ + mk _ _
      rw [← map_add, Ideal.Quotient.eq, e, add_sub_cancel_left, mem_span_singleton]
      try simp only [mul_assoc]
      exact dvd_mul_right _ _⟩, fun _ => rfl⟩
  obtain ⟨φ, ⟨a, b⟩, -⟩ := parameter_lift_mod_ideal el hp U U.pad.2 (mem_span_singleton_self _) (U.j.comp σ) τ y (fun a => (e _).trans
    (Ideal.Quotient.eq.2 (by simpa using witt_lift_of_coordinate_congruence U.j (affine_lie_morphism_of_torsion_fixed a))).symm) fun i => (e _).trans (Ideal.Quotient.eq.2 (h i)).symm
  exact ⟨φ, fun f => Ideal.Quotient.eq.1 ((a f).trans (e f)), b⟩
theorem dual_basis_sum_smul (dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0) (v : Fin m → complex_coordinate_condition n R) (i) : ∑ j, a.d i (a.t j) • v j = v i := by
  simp [dt]
theorem ad_map_1 (d : DualDerivationBasis A) (v : complex_coordinate_condition n A) : ad H.L A (d ∘ v) = (ad H.L A v).map d := by
  ext; simp [ad_entry, mul_comm]
theorem derivation_commutator_identity {M : Type} [Ring M] {e a b s B C B' C' u v u' v' : M} (ha : a + e * B = B' * e) (hb : b + e * C = C' * e)
    (shifted_commutator_sandwich_eq_zero : s + (b * B + e * u) = u' * e + B' * b) (mul_106 : s + (a * C + e * v) = v' * e + C' * a) (h : v - u = B * C - C * B) :
    (v' - u') * e = (B' * C' - C' * B') * e := by
  obtain rfl := eq_sub_of_add_eq ha
  obtain rfl := eq_sub_of_add_eq hb
  obtain rfl := eq_add_of_sub_eq h
  rw [sub_mul, ← sub_eq_iff_eq_add.2 shifted_commutator_sandwich_eq_zero, ← sub_eq_iff_eq_add.2 mul_106]; noncomm_ring
theorem map_exp_eq_ad_mul_exp (E : PairedRepresentationBounds H μ A) (z : wit_100 H μ Λ Z) (d : DualDerivationBasis A) : (ex H Z).map d = ad H.L A (d ∘ Z) * ex H Z := by
  have z' : wit_100 H μ Λ (d ∘ Z) := fun i e => z i fun c => e ((congrArg d c).trans (map_zero d))
  have c : ad H.L A Z * ad H.L A (d ∘ Z) = ad H.L A (d ∘ Z) * ad H.L A Z := by rw [← sub_eq_zero, ← L.ad_mul_vec_eq_commutator, E.norm_bound_operator_action z z', L.ad_zero_2]
  have i : d (Ring.inverse 2) = 0 := by
    have := congrArg d E.exists_rescaled_parameter_bounds
    rw [d.map_one_eq_zero, mul_two, map_add] at this
    rw [← one_mul (d _), ← E.exists_rescaled_parameter_bounds, mul_assoc, two_mul, this, mul_zero]
  rw [ex, Matrix.map_add _ (map_add d), Matrix.map_add _ (map_add d), one_map_dual_derivation, Matrix.map_smul _ _ fun a => by simp [i], sq,
    finite_scale_index.SelfAdjointLieProjection.PeriodGrowthBounds.derivation_map_matrix_mul, ← ad_map_1, c, ← two_smul A, smul_smul, E.exists_rescaled_parameter_bounds, mul_add, mul_add, mul_smul_comm, E.exi_200 z' z z, smul_zero, add_zero,
    zero_add, mul_one, one_smul]
theorem exp_mem_growth_group (E : PairedRepresentationBounds H μ A) (z : wit_100 H μ ⊤ Z) : ex H Z ∈ growth_subalgebra.G H ⊤ ⊤ := by
  have o : ∀ i, wit_100 H μ ⊤ (Pi.single i (Z i)) := fun i j e => by
    obtain rfl : j = i := by_contra fun c => e (Pi.single_eq_of_ne c _)
    exact z j (by rwa [Pi.single_eq_same] at e)
  have o' : ∀ i, ex H (Pi.single i (Z i)) ∈ growth_subalgebra.G H ⊤ (⊤ : Subring A) := fun i => by
    by_cases c : Z i = 0
    · rw [c, Pi.single_zero, PairedRepresentationBounds.ex_zero_2]; exact one_mem _
    rw [show Pi.single i (Z i) = Z i • (Pi.single i 1 : complex_coordinate_condition n A) by rw [← Pi.single_smul, smul_eq_mul, mul_one], ex, L.ad_smul_of_comm_ring, smul_pow,
      smul_smul]
    exact growth_subalgebra.binary_lie_comparison_property.root_element_mem_1 (growth_subalgebra.binary_lie_comparison_property.weight_ne_zero_of_dot_ne_zero (ν := μ) (by rw [(z i c).1]; norm_num)) trivial trivial
  have : ∀ s : Finset (Fin n), wit_100 H μ ⊤ (∑ i ∈ s, Pi.single i (Z i)) ∧ ex H (∑ i ∈ s, Pi.single i (Z i)) ∈ growth_subalgebra.G H ⊤ (⊤ : Subring A) :=
    fun s => Finset.sum_induction _ (fun v => wit_100 H μ ⊤ v ∧ ex H v ∈ growth_subalgebra.G H ⊤ (⊤ : Subring A)) (fun _ _ a b =>
      ⟨valuation_tuple_equivalent.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ (⊤ : growth_subalgebra.IntegralLieBracketBasis l)}) a.1 b.1, E.determinant_product_equations_add a.1 b.1 ▸ mul_mem a.2 b.2⟩)
      ⟨fun _ e => (e rfl).elim, PairedRepresentationBounds.ex_zero_2 (H := H) (A := A) ▸ one_mem _⟩ fun i _ => ⟨o i, o' i⟩
  exact Finset.univ_sum_single Z ▸ (this _).2
theorem bifiltration_of_scaled (r : IsRegular (p : A)) (h : RingBifiltration H μ (bounded_bilinear_relation_complexity p H μ A * g)) : RingBifiltration H μ g := fun i j q =>
  (r.pow _).1 (((diagonal_mul _ _ _ _).symm.trans (h i j q)).trans (mul_zero _).symm)
theorem is_unit_of_bifiltration_2 (E : PairedRepresentationBounds H μ A) (h : valuation_transform_condition H Λ g) (f : RingBifiltration H μ g) : IsUnit (exists_computable_bound H (-μ) g) :=
  nonsing_inv_nonsing_inv g (analytic_at_det_of_entries h) ▸ E.exi_106.is_unit_inverse_weight_transform (eval_fixed_of_mem h) (by
    rw [neg_neg]; exact (isUnit_iff_isUnit_det _).1 (E.bifiltration_bound_is_unit (eval_fixed_of_mem h) (exists_nonzero_product_inv_mem f (analytic_at_det_of_entries h))))
theorem weighted_monomial_mem (E : PairedRepresentationBounds H μ A) (P : comm_ring_condition p A) (w : differential_family_bound p H μ ⊤ G) (f : RingBifiltration H μ G) :
    ∃ Z u, wit_100 H (-μ) ⊤ Z ∧ valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) u ∧ com_120 φ G (bounded_bilinear_relation_complexity p H μ A * u) (ex H Z) := by
  obtain ⟨k, g, shifted_commutator_sandwich_eq_zero, mul_106, g1, g2, c⟩ := E.affine_relation_bifiltration_transfer P φ w (by
    obtain ⟨g, h, rfl⟩ := w
    exact det_transformed_eq_det_neg_weight (p := p) (g := g) ▸ (isUnit_iff_isUnit_det _).1 (is_unit_of_bifiltration_2 E h (bifiltration_of_scaled P.1 f)))
  obtain ⟨Z, ⟨z, map_zeta_ratio_inv_action⟩, -⟩ := E.exi_106.exi_138 shifted_commutator_sandwich_eq_zero (is_unit_of_bifiltration_2 E shifted_commutator_sandwich_eq_zero mul_106)
  have hm := norm_kronecker_eq_mul.2 ⟨siegel_arithmetic_action_mul shifted_commutator_sandwich_eq_zero (E.exi_106.extension_condition_of_polynomial_subspace z), exists_leibniz_correction mul_106 (neg_neg μ ▸ (exp_bifiltration_and_relative_derivation (c := 0) P z).1), map_zeta_ratio_inv_action⟩
  have e : k * ex H Z * ex H (-Z) = k := by rw [mul_assoc, mul_eq_one_comm.1 (E.exi_106.ex_mul_ex_eq_one_of_add_eq_zero z), mul_one]
  generalize k * ex H Z = v at hm e
  rw [com_120] at c
  refine ⟨_, _, polynomial_subspace_neg_top z, siegel_arithmetic_action_mul (eval_fixed_of_mem (map_aeval_matrix hm φ)) (siegel_arithmetic_action_mul (norm_kronecker_eq_mul.2 ⟨g1, bifiltration_of_scaled P.1 (ring_bifiltration_of_mul_right mul_106 (analytic_at_det_of_entries shifted_commutator_sandwich_eq_zero).isRegular (c ▸ exists_leibniz_correction (induced_homology_map mul_106 φ) f)),
    g2⟩) hm), ?_⟩
  rw [com_120, ← mul_assoc, ← commutes_with_bilinear_operator (eval_fixed_of_mem (map_aeval_matrix hm φ)), mul_assoc, mul_assoc, mul_assoc g, e, ← mul_assoc _ g, c, ← e, Matrix.map_mul,
    mul_assoc, nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix hm φ))]
def exi_101 (a : ScaledLaurentMonomialData n m R) (x : R →+* A) (d : Fin m → DualDerivationBasis A) (φ : A →+* A) (G : transform_compatible n A) : ScaledLaurentMonomialData n m A :=
  ⟨fun i => x (a.t i), d, fun i => x ∘ a.A i, φ, G⟩
theorem PrimeAdicLiftingHypotheses.pull (K : PrimeAdicLiftingHypotheses p H μ) (ok : a.AffineRelationSystem p H μ Λ) (P : comm_ring_condition p A) (affine_lie_morphism_of_torsion_fixed : Lift p φ) (exists_unique_adic_variable_lift : SplitInvariantFrame p fun i => x (a.t i)) {d : Fin m → DualDerivationBasis A}
    (dt : ∀ i j, d i (x (a.t j)) = if i = j then 1 else 0) (f : ControlledFiberMap p H a φ x G) : (exi_101 a x d φ G).AffineRelationSystem p H μ Λ := by
  have := P.2
  have h : ∀ i f, d i (x f) = x (a.d i f) := fun i f => by
    rw [(local_condition_of_mem_1 ok).value_direct_sum_ge_log_card (mem_span_singleton_self (p : A)) (d i) f]; simp [dt]
  refine ⟨⟨P, affine_lie_morphism_of_torsion_fixed⟩, exists_unique_adic_variable_lift, dt, fun i c e => ok.sub i c fun z => e ((congrArg x z).trans (map_zero x)), fun i j c => ?_,
    ok.translated_coordinate_estimate.imp fun e u => ?_, fun i => ?_, (K.wn ok P affine_lie_morphism_of_torsion_fixed f).1⟩
  · show d i (x _) - d j (x _) = (ad H.L A (x ∘ _) *ᵥ (x ∘ _)) c
    rw [h, h, ← map_sub, ok.is_algebraic_of_forall_valuation_subrings, map_matrix_ad, map_mul_vec_comp_eq_comp_mul_vec]; rfl
  · have := u.map x
    rw [RingHom.map_det] at this; exact this
  · rw [← dual_basis_sum_smul (a := exi_101 a x d φ G) dt (exi_101 a x d φ G).A i]; exact (K.wn ok P affine_lie_morphism_of_torsion_fixed f).2 _
variable (H) in
def bilinear_mem_span_of_mem_span (a : ScaledLaurentMonomialData n m R) (Z : complex_coordinate_condition n R) (G : transform_compatible n R) : ScaledLaurentMonomialData n m R := ⟨a.t, a.d, fun i => ex H Z *ᵥ a.A i + a.d i ∘ Z, a.φ, G⟩
theorem affine_relation_bifiltration_transfer {a : ScaledLaurentMonomialData n m A} (E : PairedRepresentationBounds H μ A) (ok : a.AffineRelationSystem p H μ ⊤) (z : wit_100 H (-μ) ⊤ Z) (w : differential_family_bound p H μ ⊤ G) (c : com_120 a.φ a.G G (ex H Z)) :
    (bilinear_mem_span_of_mem_span H a Z G).AffineRelationSystem p H μ ⊤ ∧ ∀ d, differential_transform_compatible H a (bilinear_mem_span_of_mem_span H a Z G) d (.id A) (.id A) (ex H Z) := by
  have := ok.pad.1.2
  have u := E.exi_106.ex_mul_ex_eq_one_of_add_eq_zero z
  have h : ∀ i, (ex H Z).map (a.d i) + ex H Z * ad H.L A (a.A i) = ad H.L A ((bilinear_mem_span_of_mem_span H a Z G).A i) * ex H Z := fun i => by
    rw [map_exp_eq_ad_mul_exp E.exi_106 z, (E.exi_106.extension_condition_of_polynomial_subspace z).1.2, ← add_mul, ← L.ad_add_3, add_comm]; rfl
  have fl : ∀ (x : A →+* A) d, differential_transform_compatible H a (bilinear_mem_span_of_mem_span H a Z G) d x x ((ex H Z).map x) := fun x =>
    (local_condition_of_mem_1 ok).derivation_compatibility_of_basis (η := .id A) (mem_span_singleton_self (p : A)) fun i => by
      show _ + _ * ad _ _ (∑ j, a.d i (a.t j) • a.A j) = ad _ _ (∑ j, a.d i (a.t j) • (bilinear_mem_span_of_mem_span H a Z G).A j) * _
      rw [dual_basis_sum_smul ok.dt, dual_basis_sum_smul ok.dt, h]
  have cm : ∀ i j, ((ex H Z).map (a.d i)).map (a.d j) = ((ex H Z).map (a.d j)).map (a.d i) := fun i j => Matrix.ext fun b c =>
    sub_eq_zero.1 (((local_condition_of_mem_1 ok).value_direct_sum_ge_log_card (x := .id A) (mem_span_singleton_self (p : A)) ⁅a.d j, a.d i⁆ _).trans (by
      simp [Derivation.commutator_apply, ok.dt, apply_ite (a.d _)]))
  have compatible_lift_of_unit_eval : ∀ i j, a.d i ∘ (bilinear_mem_span_of_mem_span H a Z G).A j - a.d j ∘ (bilinear_mem_span_of_mem_span H a Z G).A i = ad H.L A ((bilinear_mem_span_of_mem_span H a Z G).A i) *ᵥ (bilinear_mem_span_of_mem_span H a Z G).A j := fun i j => by
    have k := fun i j => congrArg (·.map (a.d j)) (h i)
    simp only [Matrix.map_add _ (map_add (a.d _)), finite_scale_index.SelfAdjointLieProjection.PeriodGrowthBounds.derivation_map_matrix_mul] at k
    refine E.inj ((E.exi_106.extension_condition_of_polynomial_subspace z).1.1.mul_right_cancel ?_)
    rw [L.ad_sub_1, ad_map_1, ad_map_1, L.ad_mul_vec_eq_commutator]
    exact derivation_commutator_identity (h i) (h j) (k i j) (cm j i ▸ k j i) (by
      rw [← ad_map_1, ← ad_map_1, ← L.ad_sub_1, ← L.ad_mul_vec_eq_commutator]; exact congrArg _ (funext (ok.is_algebraic_of_forall_valuation_subrings i j)))
  have translated_coordinate_estimate : ∀ i c, H.wt c ⬝ᵥ μ = -1 → (bilinear_mem_span_of_mem_span H a Z G).A i c = a.A i c := fun i c q => by
    show (ex H Z *ᵥ a.A i) c + a.d i (Z c) = _
    rw [show Z c = 0 from by_contra fun e => by
      have := (z c e).1
      rw [dotProduct_neg] at this; omega, map_zero, add_zero, ← add_sub_cancel 1 (ex H Z), add_mulVec, one_mulVec, Pi.add_apply,
      add_eq_left]
    refine Finset.sum_eq_zero (s := .univ) (f := fun j => (ex H Z - 1) c j * a.A i j) fun j _ =>
      mul_eq_zero_of_left (zero_dvd_iff.1 ((exp_bifiltration_and_relative_derivation ok.pad.1 z).2 c j ?_)) _
    have := abs_le.1 (E.w j)
    rw [dotProduct_neg, dotProduct_neg]; omega
  refine ⟨⟨ok.pad, ok.exists_unique_adic_variable_lift, ok.dt, fun _ _ _ => trivial, fun i j => congrFun (compatible_lift_of_unit_eval i j), ok.translated_coordinate_estimate.imp fun e q => by
    simpa only [fun i j => translated_coordinate_estimate i (e j).1 (e j).2.1] using q, fun i => ?_, w⟩, fl _⟩
  have := differential_transition_mul (differential_transform_inverse (g := ex H Z) (fl (.id A) _) u) (differential_transition_mul (differential_transform_identity ok i) (fl a.φ _))
  rw [← show _ = _ from c, mul_assoc, mul_eq_one_comm.1 u, mul_one] at this
  rw [← dual_basis_sum_smul ok.dt (bilinear_mem_span_of_mem_span H a Z G).A i]; exact this

namespace PrimeAdicLiftingHypotheses
variable (K : PrimeAdicLiftingHypotheses p H μ) (ok : a.AffineRelationSystem p H μ ⊤)
include K ok
theorem projection_sum_independent_of_basis (I : CompatibleRingLift p H μ σ k a U) (z : U.S →+* A) (P : comm_ring_condition p A) (affine_lie_morphism_of_torsion_fixed : Lift p φ) (f : ControlledFiberMap p H a φ (z.comp I.x) G) :
    RingBifiltration H μ G ↔ z.comp I.c.φ = φ.comp z := by
  have := P.2
  obtain ⟨⟨e1, -⟩, e2, -, G₀, pair_eq_code_of_equality, c⟩ := I.fr
  obtain ⟨o, -, u, u1, -, mem_subfield_of_algebraic_sequence⟩ := I.ok
  have symmetric_shear_conjugation : RingBifiltration H μ (G₀.map z) := by
    have d := analytic_at_det_of_entries (map_aeval_matrix (exists_bounded_projective_scaling e1) I.c.φ)
    rw [← nonsing_inv_mul_cancel_left _ G₀ d, ← show _ = _ from c, mem_subfield_of_algebraic_sequence]
    exact induced_homology_map (exists_leibniz_correction (exists_nonzero_product_inv_mem (induced_homology_map e2 _) d) (exists_leibniz_correction (exists_leibniz_correction (ring_bifiltration_diagonal_1 _) (norm_kronecker_eq_mul.1 u1).2.1) e2)) z
  refine ⟨fun h => ?_, fun e => (K.exists_unique_controlled_fiber_map ok P affine_lie_morphism_of_torsion_fixed _).unique (controlled_fiber_map_comp pair_eq_code_of_equality z e.symm) f ▸ symmetric_shear_conjugation⟩
  have r := is_regular_det_of_prime_regular P.1 ((K.g_of_lefschetz_and_symmetric_operators P).padic_subfield_of_differential_bound_1 (eventually_comap_eq (K.wn ok U.pad o.pad.2 pair_eq_code_of_equality).1 z))
  have dyadic_quadratic_valuation_bound := frobenius_lifts_congruent (x := z) affine_lie_morphism_of_torsion_fixed o.pad.2
  obtain ⟨Y, t, -⟩ := K.exists_unique_self_adjoint_projection ok P (x := (z.comp I.c.φ).comp I.x) (x' := (φ.comp z).comp I.x) fun f => dyadic_quadratic_valuation_bound _
  obtain ⟨pol_105, t0, rfl⟩ := pair_eq_code_of_equality
  obtain rfl : Y * (pol_105 * a.G.map I.x).map z = G := (K.exists_unique_controlled_fiber_map ok P affine_lie_morphism_of_torsion_fixed _).unique ⟨_, K.automorphy_factor_action ok P (self_adjoint_lie_projection_map_1 z (witt_lift_of_coordinate_congruence z) t0) t, by
    rw [Matrix.map_mul, mul_assoc]; rfl⟩ f
  have q := K.exists_congruent_lift_of_small_coordinates (Z := 0) ok P (fun _ e => (e rfl).elim) ((z.comp I.c.φ).comp I.x)
  simp only [smul_zero, PairedRepresentationBounds.ex_zero_2, mul_one] at q
  have q := q.unique ⟨t.1, Y, t, ring_bifiltration_of_mul_right symmetric_shear_conjugation r h⟩ ⟨(K.self_adjoint_projection_refl ok P _).1, 1, K.self_adjoint_projection_refl ok P _, ring_bifiltration_diagonal_1 _⟩
  exact (SplitInvariantFrame.ext o.exists_unique_adic_variable_lift (mem_span_singleton_self _) dyadic_quadratic_valuation_bound fun i => by
    rw [(I.matrix_lattice_of_coprime_level i).2, ← (I.matrix_lattice_of_coprime_level i).1]; exact RingHom.congr_fun q _).symm
variable (el : polynomial_integrality_principle) (eval_sum_smul_basis : mv_polynomial_integrality) (w : FourierJacobiConditions p W) (affine_lie_morphism_of_torsion_fixed : Lift p σ)
include el eval_sum_smul_basis w affine_lie_morphism_of_torsion_fixed
theorem exists_compatible_lift_zero (x : R →+* U.S) (matrix_lattice_of_coprime_level : ∀ i, x (a.t i) = U.t i) (u : IsUnit (exists_open_root_multiplicity_bound H μ (a.G.map x))) :
    ∃ I : CompatibleRingLift p H μ σ 0 a U, I.x = x := by
  have P := U.pad
  have E := K.g_of_lefschetz_and_symmetric_operators P
  have := P.2
  obtain ⟨g, g1, g2⟩ := eventually_comap_eq ok.wn x
  obtain ⟨Z, ⟨z, map_zeta_ratio_inv_action⟩, -⟩ := E.exi_138 (eval_fixed_of_mem g1) (E.is_unit_inverse_weight_transform g1 (by rwa [g2, det_transformed_eq_det_neg_weight] at u))
  obtain ⟨x', ⟨dyadic_quadratic_valuation_bound, Y, t, mixed_anticommutator_eq_scaled_delta⟩, -⟩ := K.exists_congruent_lift_of_small_coordinates ok P z (x.comp a.φ)
  obtain ⟨φ, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_frobenius_lift_1 el K.hp U affine_lie_morphism_of_torsion_fixed (fun i => x' (a.t i)) fun i => by
    simpa [matrix_lattice_of_coprime_level] using add_mem (dyadic_quadratic_valuation_bound (a.t i)) (Ideal.mem_comap.1 (witt_lift_of_coordinate_congruence x (ok.pad.2 (a.t i))))
  obtain rfl : φ.comp x = x' := SplitInvariantFrame.ext ok.exists_unique_adic_variable_lift (mem_span_singleton_self (p : U.S)) (fun f => by
    simpa using sub_mem (frobenius_lifts_congruent (x := x) f1 ok.pad.2 f) (dyadic_quadratic_valuation_bound f)) fun i => (congrArg φ (matrix_lattice_of_coprime_level i)).trans (map_ring_bifiltration_exp_mul_exp i)
  have f : ControlledFiberMap p H a φ x (Y * a.G.map x) := ⟨Y, t, rfl⟩
  have evaluate_relation_family : RingBifiltration H μ (Y * a.G.map x) := ring_bifiltration_of_mul_right map_zeta_ratio_inv_action (analytic_at_det_of_entries (siegel_arithmetic_action_mul (eval_fixed_of_mem g1) (E.extension_condition_of_polynomial_subspace z))).isRegular (by
    rw [g2, mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries g1), E.scaling_intertwines_exponential z, ← mul_assoc]; exact exists_leibniz_correction mixed_anticommutator_eq_scaled_delta (ring_bifiltration_diagonal_1 _))
  obtain ⟨Z, v, z, v1, c⟩ := weighted_monomial_mem (φ := φ) E P (K.wn ok P f1 f).1 evaluate_relation_family
  obtain ⟨-, d, hd, -⟩ := eval_sum_smul_basis p W m U w
  obtain ⟨o, fl⟩ := affine_relation_bifiltration_transfer E (K.pull ok P f1 ((funext matrix_lattice_of_coprime_level).symm ▸ split_invariant_frame_parameters el w U) (fun i j => (matrix_lattice_of_coprime_level j).symm ▸ (hd i).2 j) f) z
    ⟨_, (norm_kronecker_eq_mul.1 v1).1, rfl⟩ c
  exact ⟨⟨x, _, ex H Z, fun i => ⟨matrix_lattice_of_coprime_level i, matrix_lattice_of_coprime_level i⟩, ⟨o, f2, v, v1, fun _ _ => mem_span_singleton.2 ((pow_zero (p : U.S)).symm ▸ one_dvd _),
    rfl⟩, ⟨(E.exi_106.extension_condition_of_polynomial_subspace z).1, fun _ _ s => E.map_exp_sub_of_intertwines s Z ▸ exp_mem_growth_group (E.exi_106.map s) fun i e => z i fun q =>
      e ((congrArg s q).trans (map_zero s))⟩, neg_neg μ ▸ (exp_bifiltration_and_relative_derivation (c := 0) P z).1, fl, _, f, c⟩, rfl⟩
omit ok in
theorem exists_compatible_lift_of_automorphism (I : CompatibleRingLift p H μ σ k a U) (V : RingExtensionWithParameters p W m) (π : U.S →+* V.S) (h : SurjectiveParabolicLieEndomorphism U V π) : ∃ I', I.ring_lift_compatible I' π := by
  have := V.pad.2
  obtain ⟨⟨e1, e0⟩, e2, fl, G₀, pair_eq_code_of_equality, c⟩ := I.fr
  obtain ⟨o, -, u, u1, u0, mem_subfield_of_algebraic_sequence⟩ := I.ok
  have matrix_lattice_of_coprime_level := fun i => (congrArg π (I.matrix_lattice_of_coprime_level i).2).trans (h.2 i)
  obtain ⟨φ, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_frobenius_lift_1 el K.hp V affine_lie_morphism_of_torsion_fixed (fun i => π (I.c.φ (I.c.t i))) fun i => by
    simpa [matrix_lattice_of_coprime_level] using witt_lift_of_coordinate_congruence π (o.pad.2 (I.c.t i))
  have e : φ.comp π = π.comp I.c.φ := SplitInvariantFrame.ext o.exists_unique_adic_variable_lift (mem_span_singleton_self _) (frobenius_lifts_congruent f1 o.pad.2) fun i =>
    (congrArg φ (matrix_lattice_of_coprime_level i)).trans (map_ring_bifiltration_exp_mul_exp i)
  obtain ⟨-, d, hd, -⟩ := eval_sum_smul_basis p W m V w
  have h_loc_5659 : ∀ δ, differential_transform_compatible H a I.c δ (π.comp I.x) π (I.e.map π) := fun δ => differential_transform_inverse ((local_condition_of_mem_1 o).derivation_compatibility_of_basis (mem_span_singleton_self (p : V.S))
    (fun i => differential_transform_inverse (fl _) (nonsing_inv_mul _ (analytic_at_det_of_entries (exists_bounded_projective_scaling e1)))) δ) (by
      rw [← Matrix.map_mul, mul_nonsing_inv _ (analytic_at_det_of_entries (exists_bounded_projective_scaling e1)), Matrix.map_one _ (map_zero π) (map_one π)])
  exact ⟨⟨π.comp I.x, exi_101 I.c π d φ (I.c.G.map π), I.e.map π, fun i => ⟨(congrArg π (I.matrix_lattice_of_coprime_level i).1).trans (h.2 i), matrix_lattice_of_coprime_level i⟩,
    ⟨K.pull o V.pad f1 ((funext matrix_lattice_of_coprime_level).symm ▸ split_invariant_frame_parameters el w V) (fun i j => (matrix_lattice_of_coprime_level j).symm ▸ (hd i).2 j) (K.controlled_fiber_map_of_commutes o V.pad e), f2, _, map_aeval_matrix u1 π,
      valuation_endomorphism_map_one u0 π, show I.c.G.map π = _ by rw [mem_subfield_of_algebraic_sequence, Matrix.map_mul, map_canonical_polynomial]⟩, ⟨(map_aeval_matrix (exists_bounded_projective_scaling e1) π).1, fun F _ s => e0 F (s.comp π)⟩,
    induced_homology_map e2 π, h_loc_5659, _, controlled_fiber_map_comp pair_eq_code_of_equality π e, map_of_intertwining c π e⟩, h, rfl, rfl, e, rfl, fun _ => rfl⟩
end PrimeAdicLiftingHypotheses
theorem exists_filtered_evaluation (el : polynomial_integrality_principle) (eval_sum_smul_basis : mv_polynomial_integrality) : integral_polynomial_condition_7 := uniform_paired_coordinate_condition_of_lifting fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ e _ _ w affine_lie_morphism_of_torsion_fixed => by
  subst e
  exact ⟨K.exists_compatible_lift_zero ok el eval_sum_smul_basis w affine_lie_morphism_of_torsion_fixed, fun _ I => ⟨K.exists_compatible_lift_of_automorphism el eval_sum_smul_basis w affine_lie_morphism_of_torsion_fixed I, fun _ _ _ z _ => K.projection_sum_independent_of_basis ok I z⟩⟩

end finite_scale_index.period_coordinate_list.polynomial_differentiation_condition_1
