import P.AdjointGeneratingTriple_M51162
import P.PadicComplexValuation_M83859
import P.ValuationPowDegreeLeOfTotalDegreeLe_M73492

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.M
open Matrix finite_scale_index.L finite_scale_index.LT.A Polynomial IntermediateField
variable {D : IsHypersurfacePresentation} {K K' : Type} [Field K] [Field K']

theorem exists_large_padic_embedding [CharZero K] [FiniteDimensional ℚ K] : ∃ (r : ℕ) (_ : Fact r.Prime), 16 ≤ r ∧ Nonempty (K →+* ℚ_[r]) := by
  have den : ∀ p : ℚ[X], ∃ N : ℤ, N ≠ 0 ∧ ∃ q : ℤ[X], q.map (algebraMap ℤ ℚ) = N * p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q a b =>
      obtain ⟨x, x0, u, a⟩ := a
      obtain ⟨y, frame_residual, w, b⟩ := b
      exact ⟨x * y, mul_ne_zero x0 frame_residual, y * u + x * w, by simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_intCast, a, b]; push_cast; ring⟩
    | monomial k a => exact ⟨a.den, by simp, monomial k a.num, by
        rw [map_monomial, ← map_intCast (C : ℚ →+* ℚ[X]), C_mul_monomial, Int.cast_natCast, Rat.den_mul_eq_num]; rfl⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic α)).exists_integral_multiple
  have top : ⊤ ≤ ℚ⟮d • α⟯ := hα ▸ adjoin_simple_le_iff.2 (by
    have := mul_mem (inv_mem (intCast_mem _ d)) (mem_adjoin_simple_self ℚ (d • α))
    rwa [show (d : K)⁻¹ * d • α = α by rw [zsmul_eq_mul, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 d0)]] at this)
  generalize d • α = θ at i top
  have e := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i
  have sp : ((minpoly ℤ θ).map (algebraMap ℤ ℚ)).Separable := e ▸ Algebra.IsSeparable.isSeparable ℚ θ
  obtain ⟨c, h⟩ := H.PrimeReduction.linear_dependence_of_minpoly_degree_bound _ (minpoly.monic i) (minpoly.natDegree_pos i) sp
  obtain ⟨u, w, b⟩ := sp
  obtain ⟨x, x0, u, hu⟩ := den u
  obtain ⟨y, frame_residual, w, hw⟩ := den w
  replace b : y * u * minpoly ℤ θ + x * w * derivative (minpoly ℤ θ) = (x * y : ℤ) := map_injective _ (algebraMap ℤ ℚ).injective_int (by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_intCast, hu, hw, ← derivative_map]
    push_cast; linear_combination (x * y : ℚ[X]) * b)
  obtain ⟨l, a, lp, l1, exists_square_decomposition_of_quartic, -, -, exi_119⟩ := h ((x * y).natAbs + 16) _ (by omega) (mul_ne_zero x0 frame_residual) (by
    rw [Int.abs_eq_natAbs]; exact_mod_cast (Nat.le_add_right _ 16).trans Nat.lt_two_pow_self.le)
  have := Fact.mk lp
  have ev : ∀ p : ℤ[X], ‖aeval (a : ℤ_[l]) p‖ < 1 ↔ (l : ℤ) ∣ p.eval a := fun p => by
    rw [show aeval (a : ℤ_[l]) p = (p.eval a : ℤ) from aeval_algebraMap_apply_eq_algebraMap_eval a p, PadicInt.norm_int_lt_one_iff_dvd]
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := minpoly ℤ θ) (a := (a : ℤ_[l])) (by
    rw [(PadicInt.norm_le_one _).eq_or_lt.resolve_right (mt (ev (derivative _)).1 fun k => exists_square_decomposition_of_quartic (by
      have := congrArg (eval a) b
      rw [eval_add, eval_mul, eval_mul (q := derivative _), eval_intCast, Int.cast_id] at this
      exact this ▸ (exi_119.mul_left _).add (k.mul_left _))), one_pow]
    exact (ev _).2 exi_119)
  exact ⟨l, this, by omega, ⟨((adjoin.powerBasis (i.tower_top (A := ℚ))).lift (algebraMap ℤ_[l] ℚ_[l] z) (by
    rw [adjoin.powerBasis_gen, minpoly_gen, e, aeval_map_algebraMap, aeval_algebraMap_apply, hz, map_zero])).toRingHom.comp
      ((RingHom.id K).codRestrict ℚ⟮θ⟯ fun _ => top trivial)⟩⟩

section
variable {V V' : Type} [AddCommGroup V] [AddCommGroup V'] {b : V → V → V} {b' : V' → V' → V'} {Z : Fin 3 → Fin 3 → V} (Φ : V →+ V')
theorem Bou_100.map (h : Bou_100 b Z) {P : V → Prop} (m : ∀ i j, P (Z i j)) (c : ∀ x y, P x → P y → P (b x y) ∧ b' (Φ x) (Φ y) = Φ (b x y)) :
    Bou_100 b' fun i j => Φ (Z i j) := fun i j d => ⟨by
  rw [(c _ _ (m _ _) (m _ _)).2, (c _ _ (m _ _) (c _ _ (m _ _) (m _ _)).1).2, (h i j d).1, map_neg, map_add], fun k p q => by
  simp only [(c _ _ (m _ _) (m _ _)).2, (h i j d).2 k p q, map_zero, and_self]⟩
theorem Bou_100.matrix_bound_of_split_map (h : Bou_100 b' fun i j => Φ (Z i j)) (n : Function.Injective Φ) (c : ∀ x y, b' (Φ x) (Φ y) = Φ (b x y)) : Bou_100 b Z :=
  fun i j d => by simpa only [c, ← map_add, ← map_neg, n.eq_iff, map_eq_zero_iff Φ n] using h i j d
end
theorem map_matrix_ad (φ : K →+* K') (x y : complex_coordinate_condition D.n K) : ad D.L K' (φ ∘ x) *ᵥ φ ∘ y = φ ∘ (ad D.L K x *ᵥ y) := _root_.funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem polynomial_reduction_of_local_bounds {n : ℕ} {W : Submodule K (complex_coordinate_condition n K)} (h : ∀ i, Pi.single i 1 ∈ W) : W = ⊤ := eq_top_iff.2 fun x _ =>
  pi_eq_sum_univ' x ▸ sum_mem fun i _ => W.smul_mem _ (h i)
theorem AdjointGeneratingTriple.up {Z} (h : AdjointGeneratingTriple D Z) (φ : K →+* K') : AdjointGeneratingTriple D fun i j => φ ∘ Z i j :=
  ⟨h.rel.map (φ.toAddMonoidHom.compLeft _) (P := fun _ => True) (fun _ _ => trivial) fun x y _ _ => ⟨trivial, map_matrix_ad φ x y⟩, fun W a b =>
    polynomial_reduction_of_local_bounds fun i => Set.mem_of_eq_of_mem (_root_.funext fun k => by simp [Pi.single_apply]) ((h.all (W.comap
      (⟨(φ.toAddMonoidHom.compLeft _).toAddHom, fun c x => _root_.funext fun _ => map_mul φ _ _⟩ : _ →ₛₗ[φ] _)) a fun x y m =>
        show φ ∘ _ ∈ W from map_matrix_ad φ x y ▸ b _ _ m).ge (x := Pi.single i 1) trivial)⟩
theorem AdjointGeneratingTriple.exists_prime_le_of_derivative_det_not_mem [Algebra K K'] {Z} (h : AdjointGeneratingTriple D fun i j => algebraMap K K' ∘ Z i j) : AdjointGeneratingTriple D (K := K) Z := by
  refine ⟨h.rel.matrix_bound_of_split_map ((algebraMap K K').toAddMonoidHom.compLeft _) (algebraMap K K').injective.comp_left (map_matrix_ad _), fun W a b => ?_⟩
  obtain ⟨U, hU⟩ : ∃ U : Submodule K' (complex_coordinate_condition D.n K'), ∀ v, v ∈ U ↔ ∀ l : K' →ₗ[K] K, l ∘ v ∈ W :=
    ⟨⟨⟨⟨{v | ∀ l : K' →ₗ[K] K, l ∘ v ∈ W}, fun p q l => Set.mem_of_eq_of_mem (_root_.funext fun _ => map_add l _ _) (W.add_mem (p l) (q l))⟩, fun l =>
      Set.mem_of_eq_of_mem (_root_.funext fun _ => map_zero l) W.zero_mem⟩, fun c v p l => p (l ∘ₗ LinearMap.mulLeft K c)⟩, fun _ => Iff.rfl⟩
  have k : ∀ (l : K' →ₗ[K] K) (x : complex_coordinate_condition D.n K), l ∘ algebraMap K K' ∘ x = l 1 • x := fun l x => _root_.funext fun i => by
    simp [Algebra.algebraMap_eq_smul_one, mul_comm]
  have := h.all U ((hU _).2 fun l => k l _ ▸ W.smul_mem _ a) fun y => (polynomial_reduction_of_local_bounds (W := (E.ContinuousPrimeFamilies.ThetaOrbitSeparation (U : Set _) U).comap (matrix_to_derivation_polynomial D.L K'))
    fun i v m => (hU _).2 fun l => Set.mem_of_eq_of_mem (_root_.funext fun p => by
      simp [← ad_eq_structure_matrix, ad, mulVec, dotProduct, Pi.single_apply, ← zsmul_eq_mul]) (b (Pi.single i 1) _ ((hU v).1 m l))).ge (x := y) trivial
  obtain ⟨l, e⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := K'))
  exact eq_top_iff.2 fun x _ => by simpa only [k, e, one_smul] using (hU _).1 (this.ge (x := algebraMap K K' ∘ x) trivial) l

theorem raising_lowering_identities {e f y : complex_coordinate_condition D.n ℂ} (h1 : B D.L (B D.L e f) e = (2 : ℂ) • e) (h2 : B D.L (B D.L e f) f = -(2 : ℂ) • f) (h3 : B D.L f y = 0)
    (h4 : B D.L (B D.L e f) y = -y) : B D.L e (B D.L e y) = 0 ∧ B D.L f (B D.L e y) = y := by
  have k : B D.L f (B D.L e y) = y := by rw [eval_complexity_bound, h3, prod_linear_combinations_eq_det_smul f e, map_zero, add_zero, map_neg, LinearMap.neg_apply, h4, neg_neg]
  have c : ∀ u v, B D.L u * B D.L v - B D.L v * B D.L u = B D.L (B D.L u v) := fun u v =>
    LinearMap.ext fun w => sub_eq_of_eq_add (eval_complexity_bound u v w)
  have n : ∀ {u} {m : ℤ}, m ≠ 0 → B D.L (B D.L e f) u = (m : ℂ) • u → IsNilpotent (B D.L u) := fun m0 h =>
    (ad_nilpotent_of_nonzero_weight m0 (E.comm_ring_condition.fixed_or_fixed_iff_ad_eigenvalue.2 h)).map toLinAlgEquiv'
  refine ⟨inj (c f e) (by rw [c, prod_linear_combinations_eq_det_smul f e, map_neg, LinearMap.neg_apply, h2, neg_smul, neg_neg, two_smul, map_add])
    (by rw [c, prod_linear_combinations_eq_det_smul f e, map_neg, LinearMap.neg_apply, h1, two_smul, map_neg, map_add]) (n (m := -2) (by decide) (by simpa using h2))
    (n (m := 2) (by decide) (by simpa using h1)) _ ?_, k⟩
  rw [eval_complexity_bound, k, prod_linear_combinations_eq_det_smul f e, map_neg, LinearMap.neg_apply, eval_complexity_bound, h1, h4, two_smul]
  simp
theorem bounded_correspondence_of_pairing {E r A} {e f : Fin r → complex_coordinate_condition D.n ℂ} {c} (t : IndicatorDecomposition D.L E A e f c) {i j} (d : i ≠ j) (a : A i j = -1) (a' : A j i = -1) :
    Bou_100 (B D.L · ·) ![![0, e i, B D.L (e i) (e j)], ![f i, 0, e j], ![B D.L (f j) (f i), f j, 0]] := by
  have gradient_eq_fderiv_sum : ∀ i j, i ≠ j → B D.L (f i) (e j) = 0 := fun i j d => by rw [prod_linear_combinations_eq_det_smul, t.lie_generators_eq_smul j i d.symm, neg_zero]
  have s : ∀ i j, i ≠ j → A j i = -1 → _ := fun i j d a => raising_lowering_identities (t.adjoint_intertwining i) (by simpa [t.two] using t.weighted_product_bound i i) (gradient_eq_fderiv_sum i j d) (by simp [t.he, a])
  have s' : ∀ i j, i ≠ j → A j i = -1 → _ := fun i j d a => raising_lowering_identities (e := f i) (f := e i) (y := f j) (by simp [prod_linear_combinations_eq_det_smul (f i) (e i), t.weighted_product_bound, t.two])
    (by simp [prod_linear_combinations_eq_det_smul (f i) (e i), t.adjoint_intertwining]) (t.lie_generators_eq_smul i j d) (by simp [prod_linear_combinations_eq_det_smul (f i) (e i), t.weighted_product_bound, a])
  obtain ⟨a1, a2⟩ := s i j d a'
  obtain ⟨evr_100, blm_100⟩ := s j i d.symm a
  obtain ⟨c1, c2⟩ := s' j i d.symm a
  obtain ⟨d1, d2⟩ := s' i j d a'
  rw [prod_linear_combinations_eq_det_smul (e j) (e i), map_neg, neg_eq_iff_eq_neg] at evr_100 blm_100
  rw [prod_linear_combinations_eq_det_smul (f i) (f j), map_neg, neg_eq_iff_eq_neg] at d1 d2
  have u : B D.L (B D.L (e i) (e j)) (B D.L (f j) (f i)) = B D.L (e i) (f i) + B D.L (e j) (f j) := by
    rw [eval_complexity_bound, prod_linear_combinations_eq_det_smul _ (f j), blm_100, prod_linear_combinations_eq_det_smul _ (f i), prod_linear_combinations_eq_det_smul (B D.L _ _) (f i), a2, map_neg, map_neg, map_neg, prod_linear_combinations_eq_det_smul (f j), prod_linear_combinations_eq_det_smul (f i)]; simp
  have v : ∀ k, B D.L (B D.L (e i) (e j)) (B D.L (e k) (f k)) = -(A i k + A j k : ℂ) • B D.L (e i) (e j) ∧
      B D.L (B D.L (f j) (f i)) (B D.L (e k) (f k)) = (A i k + A j k : ℂ) • B D.L (f j) (f i) := fun k => by
    constructor <;> rw [prod_linear_combinations_eq_det_smul, eval_complexity_bound] <;> simp only [t.he, t.weighted_product_bound, map_smul, LinearMap.smul_apply] <;> module
  have w : ∀ k, B D.L (e k) (B D.L (e k) (f k)) = -(e k + e k) ∧ B D.L (f k) (B D.L (f k) (e k)) = -(f k + f k) := fun k =>
    ⟨by rw [prod_linear_combinations_eq_det_smul, t.adjoint_intertwining, two_smul], by rw [prod_linear_combinations_eq_det_smul (f k) (e k), map_neg, ← prod_linear_combinations_eq_det_smul, t.weighted_product_bound, t.two, neg_smul, Int.cast_ofNat, two_smul]⟩
  intro p q n
  fin_cases p <;> fin_cases q <;> first | exact (n rfl).elim | simp [Fin.forall_fin_succ, w, a1, a2, evr_100, blm_100, c1, c2, d1, d2, t.lie_generators_eq_smul _ _ d,
    t.lie_generators_eq_smul _ _ d.symm, gradient_eq_fderiv_sum _ _ d, gradient_eq_fderiv_sum _ _ d.symm, prod_linear_combinations_eq_det_smul (B D.L (e i) (e j)) (e _), prod_linear_combinations_eq_det_smul (B D.L (e i) (e j)) (f _), prod_linear_combinations_eq_det_smul (B D.L (f j) (f i)) (e _),
    prod_linear_combinations_eq_det_smul (B D.L (f j) (f i)) (f _), prod_linear_combinations_eq_det_smul (B D.L (f j) (f i)) (B D.L (e i) (e j)), u, v, a, a', t.two]
  all_goals module
theorem stable_subspace_basis_mem {E r A} {e f : Fin r → complex_coordinate_condition D.n ℂ} {c} (t : IndicatorDecomposition D.L E A e f c) (operator_relations_of_anticommutation : Lie.PairedAnticommutationRelations A) (auxiliary_polynomial_substitution_1 : ∀ i j, A i j = A j i)
    {U : Submodule ℂ (complex_coordinate_condition D.n ℂ)} (b : ∀ w ∈ U, ∀ x, B D.L w x ∈ U) {i} (h : e i ∈ U) (k) : e k ∈ U ∧ f k ∈ U := by
  have := (operator_relations_of_anticommutation.con {k | e k ∈ U} ⟨i, h⟩ fun k p l n => by
    have := b _ (b _ p (f k)) (e l)
    rwa [t.he, U.smul_mem_iff (Int.cast_ne_zero.2 ((auxiliary_polynomial_substitution_1 l k).trans_ne n))] at this).ge (Set.mem_univ k)
  have a := b _ (b _ this (f k)) (f k)
  rw [t.weighted_product_bound, U.smul_mem_iff (by simp [t.two])] at a
  exact ⟨this, a⟩
theorem matrix_entries_of_cases {V : Type} (P : V → Prop) {o a b c d e f : V} (_ : P o) (_ : P a) (_ : P b) (_ : P c) (_ : P d) (_ : P e) (_ : P f) (p q) :
    P (![![o, a, b], ![c, o, d], ![e, f, o]] p q) := by fin_cases p <;> fin_cases q <;> assumption
theorem exists_bounded_large_prime (h : valuation_differential_condition_1 D) : ∃ (r : ℕ) (_ : Fact r.Prime), 16 ≤ r ∧ ∃ Z, AdjointGeneratingTriple D (K := ℚ_[r]) Z := by
  obtain ⟨J, -, E, r, A, P, cm, F, auxiliary_polynomial_substitution_1, r2⟩ := h
  have t := exi_200 P
  have h_loc_2054 : ∀ i j, A i j = A j i := fun i j => congrFun₂ auxiliary_polynomial_substitution_1 j i
  obtain ⟨i, j, d, a⟩ : ∃ i j, i ≠ j ∧ A i j = -1 := by
    by_contra! n
    obtain ⟨w, wei_121, p⟩ := P.operator_relations_of_anticommutation.1.pos
    refine absurd ((P.operator_relations_of_anticommutation.1.con {⟨0, by omega⟩} ⟨_, rfl⟩ fun i a j b => (by_contra fun d : i ≠ j => ?_ : i = j) ▸ a).ge
      (Set.mem_univ ⟨1, r2⟩)) (by simp)
    have := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun e => by simpa [d] using congrFun e i
    simp only [star_trivial, mulVec_add, add_dotProduct, single_dotProduct, one_mul, Pi.add_apply, mulVec_single_one, col_apply,
      mul_diagonal, t.two, h_loc_2054 j i] at this
    have : A i j ≤ -2 := by have := P.operator_relations_of_anticommutation.1.neg i j d; have := n i j d; omega
    nlinarith [wei_121 i, wei_121 j]
  obtain ⟨θ, h_le_4518, -, h_loc_18791, pl, T, T1, adjoint_translation_formula⟩ := height_data_reindex cm
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : complex_coordinate_condition D.n ℂ →+ complex_coordinate_condition D.n ℂ, ∀ x, Φ x = ∑ σ ∈ T, S σ x :=
    ⟨.mk' (fun x => ∑ σ ∈ T, S σ x) fun _ _ => by simp only [map_add, Finset.sum_add_distrib], fun _ => rfl⟩
  have one : ∀ σ ∈ T, ∀ x ∈ eventually_zero_of_wronskian_eq_zero D.L P.e P.f, ∀ y ∈ eventually_zero_of_wronskian_eq_zero D.L P.e P.f, B D.L (S σ x) (Φ y) = S σ (B D.L x y) := fun σ m x a y b => by
    rw [hΦ, map_sum, Finset.sum_eq_single_of_mem σ m fun ρ m' n => t.adjoint_commutator_estimate F (fun p => n (adjoint_translation_formula _ m _ m' (p θ h_le_4518 h_loc_18791)).symm) a b, action_map_binary_operation]
  have partial_derivative_relations := bounded_correspondence_of_pairing t d a (h_loc_2054 j i ▸ a)
  generalize int_109 : ![![0, P.e i, B D.L (P.e i) (P.e j)], ![P.f i, 0, P.e j], ![B D.L (P.f j) (P.f i), P.f j, 0]] = Z at partial_derivative_relations
  have mZ : ∀ p q, Z p q ∈ eventually_zero_of_wronskian_eq_zero D.L P.e P.f ∧ GeneratedFunctionAlgebra E (Z p q) := int_109 ▸ matrix_entries_of_cases (fun x => x ∈ eventually_zero_of_wronskian_eq_zero D.L P.e P.f ∧ GeneratedFunctionAlgebra E x)
    ⟨zero_mem _, fun _ => zero_mem E⟩ ⟨basis_vector_mem i, t.mul_idempotent_both i⟩ ⟨bracket_mem (basis_vector_mem i) (basis_vector_mem j), (t.mul_idempotent_both i).exists_integral_commutator_expansion (t.mul_idempotent_both j)⟩ ⟨coordinate_mem_generated_set i, t.matrix_coordinate_polynomial_of_nondegenerate i⟩ ⟨basis_vector_mem j, t.mul_idempotent_both j⟩
    ⟨bracket_mem (coordinate_mem_generated_set j) (coordinate_mem_generated_set i), (t.matrix_coordinate_polynomial_of_nondegenerate j).exists_integral_commutator_expansion (t.matrix_coordinate_polynomial_of_nondegenerate i)⟩ ⟨coordinate_mem_generated_set j, t.matrix_coordinate_polynomial_of_nondegenerate j⟩
  have := cm.1
  obtain ⟨l, _, l1, ⟨φ⟩⟩ := exists_large_padic_embedding (K := E)
  suffices H : AdjointGeneratingTriple D fun p q => Φ (Z p q) from ⟨l, ‹_›, l1, _, (AdjointGeneratingTriple.exists_prime_le_of_derivative_det_not_mem (K' := ℂ) (Z := fun p q k => ⟨Φ (Z p q) k, by
    rw [hΦ, Finset.sum_apply]; exact sum_mem fun σ _ => (cm.2.2 σ _ ((mZ p q).2 k)).1⟩) H).up φ⟩
  refine ⟨partial_derivative_relations.map Φ (P := (· ∈ eventually_zero_of_wronskian_eq_zero D.L P.e P.f)) (fun p q => (mZ p q).1) fun x y a b => ⟨bracket_mem a b, ?_⟩, fun W w id => ?_⟩
  · show B D.L (Φ x) (Φ y) = Φ (B D.L x y)
    rw [hΦ x, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun σ m => one σ m x a y b, hΦ]
  replace w : Φ (P.e i) ∈ W := by subst int_109; exact w
  have id' : ∀ w ∈ W, ∀ b, B D.L w b ∈ W := fun w m b => by rw [prod_linear_combinations_eq_det_smul]; exact neg_mem (id b w m)
  have al : ∀ σ ∈ T, ∀ k, P.e k ∈ W.comap (S σ) ∧ P.f k ∈ W.comap (S σ) := fun σ m => by
    refine stable_subspace_basis_mem t P.operator_relations_of_anticommutation.1 h_loc_2054 (fun w m b => ?_) (i := i) ((Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_)
    · rw [Submodule.mem_comap, action_map_binary_operation]; exact id' _ m _
    · rw [← t.adjoint_intertwining, Submodule.mem_comap, ← one σ m _ (bracket_mem (basis_vector_mem i) (coordinate_mem_generated_set i)) _ (basis_vector_mem i)]; exact id _ _ w
  refine eq_top_iff.2 fun x _ => LT.A.gen P (fun x a y _ => id' x a y) (fun ρ k => ?_) (mem_cell_iff_scaled_bounds.2 fun _ => trivial)
  obtain ⟨σ, m, e⟩ := T1 ρ
  obtain h | h := (pl _ _ e).exists_rescaled_parameter_bounds cm
  · rw [(t.mul_idempotent_both k).congr h]; exact (al σ m k).1
  · rw [(t.mul_idempotent_both k).conj h, (t.mul_idempotent_both k).ope_100 cm, t.matrix_transform_bound_mono_1]; exact Submodule.smul_mem (W.comap (S σ)) _ (al σ m k).2

end finite_scale_index.polynomial_differentiation_condition_1.M
