import P.AnalyticParametrization_M78877
import P.IsIntegralOfPrimeLocalTests_M89294
import P.LocalCongruenceOfIntertwining_M77392
import P.EventuallyTransferToAlgClosedFields_M12260

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M.PolynomialEvaluation_5
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.constantZero_1 finite_scale_index.exists_large_orbit_image_subset MvPolynomial Set Function PolynomialMethods.K AckermannBounds_1
open Algebra (adjoin subset_adjoin)
open Fintype (card)
open scoped Classical
section
variable {k E κ : Type} [Field k] [CommRing E] [Algebra k E] [Fintype κ] {O : Subring k} {b : ℕ} {z : κ → E}
omit [Fintype κ] in
theorem uniform_points_of_dehomogenization_2 {P : MvPolynomial κ k} (h : ∀ a, P.coeff a ∈ O) : ∃ Q, map O.subtype Q = P :=
  mem_range_map_iff_coeffs_subset.2 fun _ u => let ⟨a, _, e⟩ := mem_coeffs_iff.1 u; ⟨⟨_, h a⟩, e.symm⟩
theorem exists_finite_bihomogeneous_relations (p : MvPolynomial κ k → Prop) : ∃ (ν : Type) (_ : Fintype ν) (g : ν → MvPolynomial κ k), card ν ≤ (b + 1) ^ card κ ∧
    (∀ l, ZeroFreePolydisc b (g l) ∧ p (g l)) ∧ Ideal.span {P | ZeroFreePolydisc b P ∧ p P} = Ideal.span (range g) := by
  obtain ⟨t, a, e, i⟩ := exists_linearIndependent k {P | ZeroFreePolydisc b P ∧ p P}
  have s : range (Subtype.val : t → _) ≤ Submodule.span k (range fun m : MonomialPhaseOperator κ b => monomial (local_congruence_of_intertwining m) (1 : k)) := by
    rintro _ ⟨P, rfl⟩
    rw [← reconstruct_from_coefficients (a P.2).1.1]
    exact Submodule.sum_mem _ fun m _ => by
      simpa [smul_monomial] using Submodule.smul_mem _ (P.1.coeff (local_congruence_of_intertwining m)) (Submodule.subset_span (R := k) (mem_range_self
        (f := fun m : MonomialPhaseOperator κ b => monomial (local_congruence_of_intertwining m) (1 : k)) m))
  have := i.finite_of_le_span_finite _ _ s
  have := Fintype.ofFinite t
  refine ⟨t, this, _, ((linearIndependent_le_span_aux' _ i _ s).trans (Fintype.card_range_le _)).trans_eq (by simp), fun l => a l.2, ?_⟩
  rw [Subtype.range_coe]
  exact le_antisymm (Ideal.span_le.2 fun P u => Submodule.span_subset_span k _ t (e.ge (Submodule.subset_span u))) (Ideal.span_mono a)
variable (b O) in
structure AffineRelationSystem : Prop where
  al : ∀ c, is_dependent_over_set b c → c ∈ O
  flt : ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] (M : μ → ν → MvPolynomial σ O), card σ ≤ b → card ν ≤ b →
    (∀ i l, ZeroFreePolydisc b (map O.subtype (M i l))) → ∀ (x : ν → MvPolynomial σ k) (c : μ → MvPolynomial σ O),
      (∀ i, ∑ l, map O.subtype (M i l) * x l = map O.subtype (c i)) → ∃ y : ν → _, ∀ i, ∑ l, M i l * y l = c i
variable {ν : Type} [Fintype ν] {g : ν → MvPolynomial κ O} (o : AffineRelationSystem O b) (n : card κ ≤ b) (p : ∀ l, ZeroFreePolydisc b (map O.subtype (g l)))
  (e : RingHom.ker (aeval z : _ →ₐ[k] E) = Ideal.span (range fun l => map O.subtype (g l)))
include e
omit [Fintype κ] [Fintype ν] in
theorem symmetric_shear_conjugation (l : ν) : aeval z (g l) = 0 := (map_aeval_int_1 O z _).symm.trans (e.ge (Ideal.subset_span ⟨l, rfl⟩))
include o n p
theorem AffineRelationSystem.local_bound_matrix_image (c : card ν ≤ b) {q : MvPolynomial κ O} (h : aeval z q = 0) : q ∈ Ideal.span (range g) := by
  obtain ⟨x, u⟩ := Ideal.mem_span_range_iff_exists_fun.1 (e.le ((map_aeval_int_1 O z q).trans h))
  obtain ⟨y, v⟩ := o.flt κ Unit ν (fun _ => g) n c (fun _ => p) x (fun _ => q) fun _ => by simpa only [mul_comm] using u
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨y, by simpa only [mul_comm] using v ()⟩
theorem AffineRelationSystem.polynomial_expression_bound_map_of_monomials {μ ρ : Type} [Fintype μ] [Fintype ρ] (M : μ → ρ → MvPolynomial κ O) (c : card ρ + card μ * card ν ≤ b) (exi_122 : 1 ≤ b)
    (q : ∀ i l, ZeroFreePolydisc b (map O.subtype (M i l))) {x : ρ → E} (hx : ∀ l, x l ∈ adjoin k (range z))
    (h : ∀ i, ∑ l, aeval z (M i l) * x l ∈ adjoin O (range z)) :
    ∃ y : ρ → E, (∀ l, y l ∈ adjoin O (range z)) ∧ ∀ i, ∑ l, aeval z (M i l) * y l = ∑ l, aeval z (M i l) * x l := by
  choose x' u using fun l => adjugate_entry_mem.1 (hx l)
  choose c' v using fun i => adjugate_entry_mem.1 (h i)
  choose w t using fun i => Ideal.mem_span_range_iff_exists_fun.1 (e.le (show map O.subtype (c' i) - ∑ l, map O.subtype (M i l) * x' l ∈ _ by
    simp only [RingHom.mem_ker, map_sub, map_sum, map_mul, map_aeval_int_1, u, v, sub_self]))
  obtain ⟨y, s⟩ := o.flt κ μ (ρ ⊕ μ × ν) (fun i => Sum.elim (M i) fun j => if i = j.1 then g j.2 else 0) n (by simpa using c)
    (fun i => Sum.rec (q i) fun j => by
      rw [Sum.elim_inr]
      split_ifs
      exacts [p _, by rw [map_zero, ← C_0]; exact zero_free_polydisc_const (zero_is_dependent exi_122)]) (Sum.elim x' fun j => w j.1 j.2) c' fun i => by
      rw [sub_eq_iff_eq_add'.1 (t i).symm, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single i
        (fun j _ d => by simp [d.symm]) (by simp)]
      simp [mul_comm]
  refine ⟨fun l => aeval z (y (.inl l)), fun l => adjugate_entry_mem.2 ⟨_, rfl⟩, fun i => ?_⟩
  rw [← v, ← s, Fintype.sum_sum_type, map_add, map_sum, map_sum, Finset.sum_eq_zero (s := Finset.univ (α := μ × ν)) fun j _ => by
    rw [Sum.elim_inr, map_mul]
    split_ifs <;> simp only [symmetric_shear_conjugation e, map_zero, zero_mul], add_zero]
  simp only [map_mul, Sum.elim_inl]
end
section
variable {C E κ : Type} [CommRing C] [CommRing E] [Algebra C E] {z : κ → E} {A : Subring E} (h : ∀ f, f ∈ A ↔ f ∈ adjoin C (range z))
def mul_vec_mem_ideal : C →+* A := (algebraMap C E).codRestrict A fun c => (h _).2 (Subalgebra.algebraMap_mem _ c)
def adjoint_conjugate_bracket_coordinates (i : κ) : A := ⟨z i, (h _).2 (subset_adjoin ⟨i, rfl⟩)⟩
theorem eval_fst {σ : Type} (y : σ → A) (q : MvPolynomial σ C) : (eval₂Hom (mul_vec_mem_ideal h) y q).1 = aeval (fun i => (y i).1) q :=
  map_eval₂Hom (mul_vec_mem_ideal h) y A.subtype q
theorem aeval_ad_mul_vec_eq_zero_descends (q : MvPolynomial κ C) : (eval₂Hom (mul_vec_mem_ideal h) (adjoint_conjugate_bracket_coordinates h) q).1 = aeval z q := eval_fst h _ q
theorem exists_bounded_integer_kernel_generators {q : MvPolynomial κ C} : eval₂Hom (mul_vec_mem_ideal h) (adjoint_conjugate_bracket_coordinates h) q = 0 ↔ aeval z q = 0 := Subtype.ext_iff.trans (aeval_ad_mul_vec_eq_zero_descends h q ▸ Iff.rfl)
theorem valuation_relation_reindex : Surjective (eval₂Hom (mul_vec_mem_ideal h) (adjoint_conjugate_bracket_coordinates h)) := fun f => (adjugate_entry_mem.1 ((h _).1 f.2)).imp fun q u => Subtype.ext ((aeval_ad_mul_vec_eq_zero_descends h q).trans u)
theorem eval_inclusion_eq_comp_map {σ : Type} {S : Subring E} (l : S ≤ A) (α : S →+* C) (u : ∀ c, algebraMap C E (α c) = c) (y : σ → A) :
    eval₂Hom (Subring.inclusion l) y = (eval₂Hom (mul_vec_mem_ideal h) y).comp (map α) :=
  ringHom_ext (fun c => by simpa using Subtype.ext (u c).symm) fun i => by simp
end
theorem weight_pairing_of_twisted_conjugacy {k E κ ν P : Type} [Field k] [CommRing E] [IsDomain E] [Algebra k E] [Fintype κ] [Fintype ν] [CommRing P] {O : Subring k}
    [ValuationRing O] {b R d : ℕ} {z : κ → E} {g : ν → MvPolynomial κ O} (o : AffineRelationSystem O b) (n : card κ ≤ b) (r2 : 2 ≤ R) (norm_leading_coeff_mul_le : exists_uniform_valuation_bound_of_is_algebraic^[4] R ≤ b)
    (rb' : R ≤ b) (p : ∀ l, ZeroFreePolydisc R (map O.subtype (g l)))
    (e : RingHom.ker (aeval z : _ →ₐ[k] E) = Ideal.span (range fun l => map O.subtype (g l))) (c : card ν + d + card κ * card ν ≤ b)
    {A A₀ : Subring E} (cl : ∀ f, f ∈ A ↔ f ∈ adjoin O (range z)) (top : ∀ f, f ∈ A₀ ↔ f ∈ adjoin k (range z)) {I : Fin d → κ}
    (i : AlgebraicIndependent k fun b => z (I b)) {a : A} (h : a ≠ 0) {a₀ : A₀} (complex_linear_part_basis : a₀.1 = a.1) {f : P →+* A₀}
    (u₀ : ((algebraMap A₀ (Localization.Away a₀)).comp f).Etale) (lie_generators_eq_smul : ∀ p, ∃ q, f p = eval₂Hom (mul_vec_mem_ideal top) (adjoint_conjugate_bracket_coordinates top ∘ I) q) (L : Type)
    [CommRing L] [Algebra A L] [IsLocalization.Away a L] : ((algebraMap A L).comp (eval₂Hom (mul_vec_mem_ideal cl) (adjoint_conjugate_bracket_coordinates cl ∘ I))).Etale := by
  have p' := fun l => closed_projective_embedding_mono (p l) rb'
  let r : ν ⊕ Fin d → _ := Sum.elim g fun b => X (I b)
  have pr : ∀ l, ZeroFreePolydisc R (map O.subtype (r l)) := Sum.rec p fun b => (map_X O.subtype (I b)).symm ▸ zero_free_polydisc_variable (by omega) _
  have j₀ : local_section_transform (mul_vec_mem_ideal top) (adjoint_conjugate_bracket_coordinates top) (fun l => map O.subtype (r l)) a₀ := eval_kernel_span_condition (I := I) (valuation_relation_reindex top)
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 u₀).1 (IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors fun u => h (Subtype.ext (complex_linear_part_basis.symm.trans (congrArg Subtype.val u))))) lie_generators_eq_smul
    (fun q u => Ideal.span_mono (range_subset_iff.2 fun l => by
      exact ⟨⟨.inl l, rfl⟩, (exists_bounded_integer_kernel_generators top).2 (e.ge (Ideal.subset_span ⟨l, rfl⟩))⟩) (e.le ((exists_bounded_integer_kernel_generators top).1 u))) fun b => ⟨.inr b, map_X _ _⟩
  have j₁ : local_section_transform (mul_vec_mem_ideal cl) (adjoint_conjugate_bracket_coordinates cl) r a := fun j => by
    obtain ⟨N, x, u⟩ := j₀ j
    have v : ∀ i, ∑ l, aeval z (pderiv i (r l)) * (x l).1 = (a ^ N * (Pi.single j 1 : κ → A) i).1 := fun i => by
      have := congrArg Subtype.val (u i)
      simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, aeval_ad_mul_vec_eq_zero_descends, pderiv_map, map_aeval_int_1] at this
      refine this.trans ?_
      by_cases t : i = j <;> simp [t, complex_linear_part_basis]
    obtain ⟨w, tez_100, twm_100⟩ := o.polynomial_expression_bound_map_of_monomials n p' e (fun i l => pderiv i (r l)) (by simpa using c) (by omega) (fun i l => by
      rw [← pderiv_map]
      exact closed_projective_embedding_mono (estimate_le_of_index_le.period_mul_vec_eq_zero (pr l) r2 i) norm_leading_coeff_mul_le) (fun l => (top _).1 (x l).2) fun i => (v i).symm ▸ (cl _).1 (Subtype.prop _)
    refine ⟨N, fun l => ⟨w l, (cl _).2 (tez_100 l)⟩, fun i => Subtype.ext (.trans ?_ ((twm_100 i).trans (v i)))⟩
    simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, aeval_ad_mul_vec_eq_zero_descends]
  have nz := powers_le_nonZeroDivisors_of_noZeroDivisors h
  have := IsLocalization.isDomain_of_le_nonZeroDivisors L nz
  have := isi_100 O d
  have u := j₁.derivation_of_leibniz_1 (B := L) (I := I) (valuation_relation_reindex cl) (Sum.rec (fun l => .inl ((exists_bounded_integer_kernel_generators cl).2 (symmetric_shear_conjugation e l))) fun b => .inr ⟨b, rfl⟩)
  have u' := finite_presentation_eval_comp (B := L) (I := I) (valuation_relation_reindex cl) a ⟨Finset.univ.image g, by
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
    exact le_antisymm (Ideal.span_le.2 (range_subset_iff.2 fun l => (exists_bounded_integer_kernel_generators cl).2 (symmetric_shear_conjugation e l))) fun q t => o.local_bound_matrix_image n p' e (by omega) ((exists_bounded_integer_kernel_generators cl).1 t)⟩
  let := ((algebraMap A L).comp (eval₂Hom (mul_vec_mem_ideal cl) (adjoint_conjugate_bracket_coordinates cl ∘ I))).toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) O) L := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((IsLocalization.injective L nz).comp fun q q' t => map_injective _ O.subtype_injective (i (((map_aeval_int_1 _ _ q).trans
      ((eval_fst cl _ q).symm.trans ((congrArg Subtype.val t).trans (eval_fst cl _ q')))).trans (map_aeval_int_1 _ _ q').symm)))
  exact @etale_of_formally_unramified _ _ _ _ _ _ _ _ _ u' u
variable {F : ℕ → ℕ} {b R : ℕ} {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
theorem projective_chart_valuation_estimate (flt : intermediate_field_valuation_bound F) (o : ContainsSpecialLinear_1 b) (l : b ≤ F b) : Ab (F b) fun _ V => ∀ L, exists_germ_in_orbit b ≤ L → AffineRelationSystem (algebraic_valuation_subring V L) b := fun p hp t V v L u =>
  ⟨fun c h => have := P.dependent_map (algebraMap Alg_100 ℂ) h
    ⟨(box_parametrization_principle.arithmetic_valuation_condition_holds b _ this).2.2.2.2.2.1 p hp (l.trans_lt t) V v, u (IntermediateField.subset_adjoin _ _ this)⟩,
  fun σ μ ν _ _ M n n' q x c e => by
    have d : ∀ y i, (Matrix.of fun i l => map (algebraic_valuation_subring V L).subtype (M i l)).mulVec y i = ∑ l, map (algebraic_valuation_subring V L).subtype (M i l) * y l :=
      fun _ _ => rfl
    obtain ⟨y, s, w⟩ := flt σ μ ν b (Matrix.of fun i l => map (algebraic_valuation_subring V L).subtype (M i l)) o n n' q p hp t V v L u x fun i a => by
      rw [d, e, coeff_map]
      exact ⟨((c i).coeff a).2.1, ((c i).coeff a).2.2⟩
    choose y' s' using fun j => uniform_points_of_dehomogenization_2 (O := algebraic_valuation_subring V L) (P := y j) fun a => ⟨(w j a).1, (w j a).2⟩
    exact ⟨y', fun i => map_injective _ (algebraic_valuation_subring V L).subtype_injective (by
      simp only [map_sum, map_mul, s']
      rw [← d, s, d, e])⟩⟩
theorem val : ValuationRing (algebraic_valuation_subring V K) where
  cond' a c := by
    by_cases u : a.1 = 0
    · exact ⟨0, .inr (Subtype.ext (by simp [u]))⟩
    by_cases v : c.1 = 0
    · exact ⟨0, .inl (Subtype.ext (by simp [v]))⟩
    rcases V.mem_or_inv_mem (c.1 / a.1 : Alg_100) with h | h
    · exact ⟨⟨_, h, K.div_mem c.2.2 a.2.2⟩, .inl (Subtype.ext (mul_div_cancel₀ _ u))⟩
    · exact ⟨⟨(c.1 / a.1)⁻¹, h, K.inv_mem (K.div_mem c.2.2 a.2.2)⟩, .inr (Subtype.ext ((congrArg (c.1 * ·) (inv_div _ _)).trans
        (mul_div_cancel₀ _ v)))⟩
theorem top (f : T.R) : f ∈ m.A ⊤ ⊤ ↔ f ∈ adjoin Alg_100 (range m.z) := (vanishing_of_monomial_relations _ f).trans ⟨exists_finset_valuation_bound_of_mem_adjoin, fun u => (adjugate_entry_mem.1 u).elim fun P e =>
  (uniform_points_of_dehomogenization_2 (O := algebraic_valuation_subring ⊤ ⊤) (P := P) fun _ => ⟨trivial, trivial⟩).elim fun Q t => adjugate_entry_mem.2 ⟨Q, by rw [← map_aeval_int_1, t, e]⟩⟩
def exists_bounded_projective_scaling (T : CompatibleLevelOperators) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : T.algebraic_relation_of_cofinite_specializations V K ≃+* algebraic_valuation_subring V K :=
  ((algebraic_valuation_subring V K).equivMapOfInjective _ (algebraMap Alg_100 T.R).injective).symm
theorem adjoint_chart_relation (c : T.algebraic_relation_of_cofinite_specializations V K) : algebraMap Alg_100 T.R (exists_bounded_projective_scaling T V K c) = c := congrArg Subtype.val ((exists_bounded_projective_scaling T V K).symm_apply_apply c)
theorem exists_unique_adic_variable_lift {ν : Type} [Fintype ν] {g : ν → MvPolynomial m.κ (algebraic_valuation_subring V K)} (o : AffineRelationSystem (algebraic_valuation_subring V K) b) (n : card m.κ ≤ b) (r2 : 2 ≤ R)
    (norm_leading_coeff_mul_le : exists_uniform_valuation_bound_of_is_algebraic^[4] R ≤ b) (rb' : R ≤ b) (p : ∀ l, ZeroFreePolydisc R (map (algebraic_valuation_subring V K).subtype (g l)))
    (e : RingHom.ker (aeval m.z : _ →ₐ[Alg_100] T.R) = Ideal.span (range fun l => map (algebraic_valuation_subring V K).subtype (g l)))
    (c : card ν + (T.n + 1) + card m.κ * card ν ≤ b) {f : T.R} (hf : f ∈ adjoin Alg_100 (range m.z)) (I) (a : m.A V K) (l : T.algebraic_relation_of_cofinite_specializations V K ≤ m.A V K)
    (y : Fin (T.n + 1) → m.A V K) (complex_linear_part_basis : a.1 = f * (m.z (I 0) * m.J I)) (specialize_coefficients : ∀ b, (y b).1 = m.z (I b)) (L : Type) [CommRing L]
    [Algebra (m.A V K) L] [IsLocalization.Away a L] : ((algebraMap (m.A V K) L).comp (eval₂Hom (Subring.inclusion l) y)).Etale := by
  by_cases h : a = 0
  · have := IsLocalization.subsingleton (M := .powers a) (S := L) ⟨1, (pow_one a).trans h⟩
    exact triv _
  have cl : ∀ f, f ∈ m.A V K ↔ f ∈ adjoin (algebraic_valuation_subring V K) (range m.z) := vanishing_of_monomial_relations _
  obtain rfl : y = adjoint_conjugate_bracket_coordinates cl ∘ I := funext fun b => Subtype.ext (specialize_coefficients b)
  have l₀ : T.algebraic_relation_of_cofinite_specializations ⊤ ⊤ ≤ m.A ⊤ ⊤ := fun _ u => Subring.subset_closure (.inl u)
  obtain ⟨K₀, -, k, -⟩ := tendsto_abs_eval_sub (local_coordinate_factorization m I hf)
  obtain ⟨D, d1, d2, -⟩ := exists_chart_for_parameter_fiber m I (right_ne_zero_of_mul fun u => h (Subtype.ext (complex_linear_part_basis.trans u)))
  have i : AlgebraicIndependent Alg_100 fun b => m.z (I b) := .of_comp (IsScalarTower.toAlgHom Alg_100 T.R T.Ω)
    (algebraic_independence_of_dense_image D (fun b => (d1 b).exists_bounded_local_ideal_expansion) fun b => (d1 b).aeval_preserves_congruence (derivation_algebraic_eq_zero_2 (d1 b)) _ fun j => (d2 b j).trans (by
      simp only [pderiv_X, Pi.single_apply]
      split_ifs <;> simp))
  have := val (V := V) (K := K)
  have u := k ⊤ le_top ⊤ ⊤ rfl ⟨a.1, (top _).2 (exists_finset_valuation_bound_of_mem_adjoin ((cl _).1 a.2))⟩ l₀ (adjoint_conjugate_bracket_coordinates top ∘ I) complex_linear_part_basis (fun _ => rfl) 
    (Localization.Away (⟨a.1, (top _).2 (exists_finset_valuation_bound_of_mem_adjoin ((cl _).1 a.2))⟩ : m.A ⊤ ⊤))
  rw [eval_inclusion_eq_comp_map cl l (exists_bounded_projective_scaling T V K).toRingHom adjoint_chart_relation, ← RingHom.comp_assoc]
  exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective (mapEquiv _ (exists_bounded_projective_scaling T V K)).bijective) (weight_pairing_of_twisted_conjugacy o n r2 norm_leading_coeff_mul_le rb' p e c cl top i h rfl u
    (fun q => ⟨_, DFunLike.congr_fun (eval_inclusion_eq_comp_map top l₀ ((algebraic_valuation_subring ⊤ ⊤).subtype.comp (exists_bounded_projective_scaling T ⊤ ⊤).toRingHom) adjoint_chart_relation _) q⟩) L)
theorem lie_word_functional_of_index_bounds (G : GradedFractionGenerators F) (exists_injective_aeval_in_adjoin : subst_hom_valuation_extension F) (flt : intermediate_field_valuation_bound F) (h : entrywise_finite_place_sum m R) : Ab (F^[3] R) fun _ V => ∀ K, exists_germ_in_orbit (F^[2] R) ≤ K →
    (∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ (a : m.A V K') (l : T.algebraic_relation_of_cofinite_specializations V K' ≤ m.A V K'), a.1 = m.compare_compatible_matrix_images c →
      ((algebraMap (m.A V K') (Localization.Away a)).comp (Subring.inclusion l)).Smooth) ∧
    ((∀ I, m.J I ∈ m.A V K) ∧ ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.compare_compatible_matrix_images c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)) ∧
    ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ I (a : m.A V K') (l : T.algebraic_relation_of_cofinite_specializations V K' ≤ m.A V K') (y : Fin (T.n + 1) → m.A V K'),
      a.1 = m.compare_compatible_matrix_images c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
      ((algebraMap (m.A V K') (Localization.Away a)).comp (eval₂Hom (Subring.inclusion l) y)).Etale := fun p hp t V v => by
  have l1 : ∀ x, A 1 x ≤ F x := fun x => (Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) 8 _).trans (G.le x)
  have analytic_at_of_local_condition : ∀ x, x ≤ F x := fun x => (lt_ack_right 6 x).le.trans (l1 x)
  obtain ⟨⟨o, n, -, n', -⟩, blo_104⟩ := id h
  have o₁ : ContainsSpecialLinear_1 (F R) := o.trans (analytic_at_of_local_condition R)
  have r2 : 2 ≤ F R := le_trans (by norm_num) o₁
  replace n := n.trans (analytic_at_of_local_condition R)
  obtain ⟨ν, _, g, c, q, e⟩ := exists_finite_bihomogeneous_relations (b := F R) fun P : MvPolynomial m.κ Alg_100 => aeval m.z P = 0
  rw [← (exists_injective_aeval_in_adjoin T m R h.1).1] at e
  have : ScaleDominates (det_102 o₁) (card m.κ) 0 := ⟨n⟩
  have : ScaleDominates (det_102 o₁) T.n 0 := ⟨n'.trans (analytic_at_of_local_condition R)⟩
  have : ScaleDominates (det_102 o₁) (card ν) 2 := ⟨c.trans (o097893 (det_102 o₁) _ _)⟩
  have c1 := (bound_of_contains_special_linear o₁ (card ν + (T.n + 1) + card m.κ * card ν)).trans (l1 _)
  have c2 := (bound_of_contains_special_linear o₁ (card (Fin (T.n + 1) → m.κ) + card Unit * card ν)).trans (l1 _)
  choose J derivation_coordinate_eq_sum deriv_eq_sub_base_value using blo_104
  have H := fun K (u : exists_germ_in_orbit (F (F R)) ≤ K) => projective_chart_valuation_estimate flt (o₁.trans (analytic_at_of_local_condition _)) (analytic_at_of_local_condition _) p hp t V v K u
  choose g' e' using fun K u l => uniform_points_of_dehomogenization_2 fun a => (H K u).al _ (is_dependent_over_set_mono_1 ((q l).1.2 a) (analytic_at_of_local_condition _))
  choose J' e'' using fun K u I => uniform_points_of_dehomogenization_2 fun a => (H K u).al _ (is_dependent_over_set_mono_1 ((derivation_coordinate_eq_sum I).2 a) ((analytic_at_of_local_condition _).trans (analytic_at_of_local_condition _)))
  have E := fun K u c => exists_unique_adic_variable_lift (H K u) (n.trans (analytic_at_of_local_condition _)) r2 ((special_linear_small_rank o₁).trans (l1 _)) (analytic_at_of_local_condition _) (fun l => (e' K u l).symm ▸ (q l).1)
    ((funext (e' K u)).symm ▸ e) c1 (adjugate_entry_mem.2 ⟨_, monomial_formula_reindex m c⟩)
  have tensor_valuation_bound : ∀ K u I, aeval m.z (J' K u I) = m.J I := fun K u I => by rw [← map_aeval_int_1, e'', deriv_eq_sub_base_value]
  have g1 : ∀ K, exists_germ_in_orbit (F (F R)) ≤ K → ∀ I, m.J I ∈ m.A V K := fun K u I => (vanishing_of_monomial_relations _ _).2 (adjugate_entry_mem.2 ⟨_, tensor_valuation_bound K u I⟩)
  have g2 : ∀ K, exists_germ_in_orbit (F (F R)) ≤ K → ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.compare_compatible_matrix_images c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I) := fun K u c w => by
    obtain ⟨N, a, a1, a2⟩ := aeval_eq_zero_of_vanishing m (coordinate_mul_j_mem_adjoin m) (one_mem _) (fun x z => (m.scalar_eq_zero_of_tangent_relation x).elim fun I v => (v.1 (z I)).elim) w
    have s : ∑ I : Fin (T.n + 1) → m.κ, aeval m.z (X (I 0) * J' K u I) * a I = m.compare_compatible_matrix_images c ^ N := by simp only [map_mul, aeval_X, tensor_valuation_bound, mul_comm _ (a _), ← a2, mul_one]
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := (H K u).polynomial_expression_bound_map_of_monomials (n.trans (analytic_at_of_local_condition _)) (fun l => (e' K u l).symm ▸ closed_projective_embedding_mono (q l).1 (analytic_at_of_local_condition _)) ((funext (e' K u)).symm ▸ e)
      (fun (_ : Unit) (I : Fin (T.n + 1) → m.κ) => X (I 0) * J' K u I) c2 (one_le_two.trans (r2.trans (analytic_at_of_local_condition _))) (fun _ I => by
        rw [map_mul, map_X, e'']
        exact closed_projective_embedding_mono (zero_free_polydisc_mul_1 n (zero_free_polydisc_variable (by omega) _) (closed_projective_embedding_mono (derivation_coordinate_eq_sum I) (analytic_at_of_local_condition R)) r2) ((special_linear_small_rank o₁).trans (l1 _))) a1 fun _ => by
      rw [s]
      exact pow_mem (adjugate_entry_mem.2 ⟨monomial c 1, by simp [aeval_monomial, PadicComplexRealization.compare_compatible_matrix_images]⟩) N
    exact ⟨N, fun I => ⟨_, (vanishing_of_monomial_relations _ _).2 (mixed_anticommutator_eq_scaled_delta I)⟩, by simpa only [map_mul, aeval_X, tensor_valuation_bound, mul_comm _ (y _)] using ((y2 ()).trans s).symm⟩
  exact fun K u => ⟨fun K' l c w => jacobian_common_zero m (fun I => mul_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) (g1 K' (u.trans l) I))
    (g2 K' (u.trans l) c w) (E K' (u.trans l) c), ⟨g1 K u, g2 K u⟩, fun K' l c _ I a l' y s s' => E K' (u.trans l) c I a l' y s s' _⟩

end PolynomialMethods.M.PolynomialEvaluation_5
