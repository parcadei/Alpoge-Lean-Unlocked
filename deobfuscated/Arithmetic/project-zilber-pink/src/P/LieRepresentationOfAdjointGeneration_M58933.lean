import P.BlockMatrixCommutatorEq_M17472
import P.FiniteMatrixBound_M82571
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.ExistsBoundedAnnihilatorOfAeval_M73849

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.CoordinateMatrix
open finite_scale_index Matrix Finset MvPolynomial PolynomialMethods.AckermannBounds_1
open finite_scale_index.Top (BoundedLieFiltration)
open finite_scale_index.polynomial_differentiation_condition_1 (com_124)
open finite_scale_index.LT.M (NormalLevelSubgroup Q matrix_map_eq_of_agree_on_entries polynomial_intertwine_of_linear)
variable {F G : Sc} {R m n : ℕ} {σ τ υ ι A A' : Type} [CommRing A] [CommRing A']
theorem zero_free_polydisc_of_coeff_dependent (f : A →+* A') {P : MvPolynomial σ A} (h : ZeroFreePolydisc R P) : ZeroFreePolydisc R (map f P) :=
  ⟨(sup_mono (support_map_subset f P)).trans h.1, fun w => coeff_map f P w ▸ dependent_map f (h.2 w)⟩
theorem projective_bound_of_coeff_le (f : A →+* A') (i : Function.Injective f) {P : MvPolynomial σ A} (h : ZeroFreePolydisc R (map f P)) : ZeroFreePolydisc R P :=
  ⟨(sup_mono (support_map_of_injective P i).ge).trans h.1, fun w => dependent_of_injective_map f i (coeff_map f P w ▸ h.2 w)⟩
def lie_coordinate_transform (R : ℕ) (M : Matrix τ υ (MvPolynomial σ A)) : Prop := ∀ i j, ZeroFreePolydisc R (M i j)
theorem analytic_polynomial_of_matrix_bounds (s : InvariantTensorStabilizer) {M : Matrix τ υ ℂ} (h : WeightedIrreducibilityBounds R M) : WeightedIrreducibilityBounds R (M.map s) := fun i j => dependent_map s.toRingHom (h i j)
theorem weighted_bounds_diagonal_1 [DecidableEq ι] (b : ContainsSpecialLinear_1 R) {v : ι → A} (h : valuation_tuple_equivalent R v) : WeightedIrreducibilityBounds R (diagonal v) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, zero_is_dependent (blm_100 b)]
theorem dependent_of_special_linear (b : ContainsSpecialLinear_1 R) : is_dependent_over_set R Complex.I := ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1,
  Polynomial.natDegree_X_pow_add_C.trans_le (blm_100 b), fun i => le_trans (by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]; split_ifs <;> norm_num) (Int.ofNat_le.2 (blm_100 b (k := 2))), by simp⟩
theorem and_of_imp_right {A B : Prop} (f : B → A) (b : B) : A ∧ B := ⟨f b, b⟩
variable (g₀ : GradedFractionGenerators F) (b₀ : ContainsSpecialLinear_1 R)
include g₀ b₀
theorem mul_le_growth_bound_2 {a c : ℕ} (p : a ≤ R) (q : c ≤ R) : a * c ≤ F R := (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b₀ (j := 0) p q).trans (graded_fraction_bound_1 g₀ R)
theorem coordinate_bound_mul [Fintype σ] [Fintype ι] (c : Fintype.card ι ≤ R) (d : Fintype.card σ ≤ R) {M : Matrix τ ι (MvPolynomial σ A)}
    {N : Matrix ι υ (MvPolynomial σ A)} (u : lie_coordinate_transform R M) (v : lie_coordinate_transform R N) : lie_coordinate_transform (F R) (M * N) := fun i j =>
  closed_projective_embedding_mono (monomial_sum_bound (c.trans (le_iterate_bounded_step 8 R)) fun k _ => zero_free_polydisc_mul_1 d (u i k) (v k j) (blm_100 b₀)) (graded_fraction_bound_2 g₀ b₀ (k := 12))
theorem weighted_bounds_subst {M N : Matrix τ υ A} (u : WeightedIrreducibilityBounds R M) (v : WeightedIrreducibilityBounds R N) : WeightedIrreducibilityBounds (F R) (M - N) := fun i j => dependence_sub g₀ b₀ (u i j) (v i j)
theorem iterate_bound_zpow {x : ℂ} (h : is_dependent_over_set R x) {k : ℤ} (l : |k| ≤ R) : is_dependent_over_set (F R) (x ^ k) := by
  have p : is_dependent_over_set (F R) (x ^ k.natAbs) := by
    simpa using product_dependence_bound g₀ b₀ (s := range k.natAbs) (f := fun _ => x) ((card_range _).trans_le (by rw [Int.abs_eq_natAbs] at l; exact_mod_cast l)) fun _ _ => h
  rcases k.natAbs_eq with e | e
  · rwa [e, zpow_natCast]
  · rw [e, _root_.zpow_neg, zpow_natCast]; exact dependent_inv p
variable (ln : intermediate_field_elimination_condition_1 F)
include ln
theorem paired_splitting_comparison [Fintype σ] (c : Fintype.card σ ≤ R) {M : Matrix τ σ ℂ} {x : σ → ℂ} (s : WeightedIrreducibilityBounds R M) (v : valuation_tuple_equivalent R (M *ᵥ x))
    (i : ∀ y, M *ᵥ y = 0 → y = 0) : valuation_tuple_equivalent (F R) x := by
  obtain ⟨y, e, t, -⟩ := ((ln R σ τ M _ ⊤ b₀ c s v).1 fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x rfl
  rwa [← sub_eq_zero.1 (i (y - x) (by rw [mulVec_sub, e, sub_self]))]
theorem valuation_tuple_of_separation [Fintype σ] [DecidableEq σ] (c : Fintype.card σ ≤ R) {x : σ → ℂ} (i : ∀ y, (∀ T : (σ → ℂ) →ₗ[ℂ] Matrix τ υ ℂ,
    (∀ j, WeightedIrreducibilityBounds R (T (Pi.single j 1))) → WeightedIrreducibilityBounds R (T x) → T y = 0) → y = 0) : valuation_tuple_equivalent (F R) x := by
  have e : ∀ y l, ((of fun (l : {l : (σ → ℂ) →ₗ[ℂ] ℂ // (∀ j, is_dependent_over_set R (l (Pi.single j 1))) ∧ is_dependent_over_set R (l x)}) j => l.1 (Pi.single j 1)) *ᵥ y) l =
      l.1 y := fun y l => by
    conv_rhs => rw [pi_eq_sum_univ' y]
    simp only [map_sum, map_smul, mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (y _)]
  exact paired_splitting_comparison g₀ b₀ ln c (fun l => l.2.1) (fun l => (e x l).symm ▸ l.2.2) fun y h => i y fun T u v => Matrix.ext fun p q =>
    (e y ⟨entryLinearMap ℂ ℂ p q ∘ₗ T, fun j => u j p q, v p q⟩).symm.trans (congrFun h _)
variable [Fintype ι] [DecidableEq ι] (ci : Fintype.card ι ≤ R)
include ci
omit b₀ in
theorem lie_representation_of_adjoint_generation {L : IntegralLieBracket n} (s : EvenHeightInequalities R L) {ρ : complex_coordinate_condition n ℂ →ₗ[ℂ] Matrix ι ι ℂ} (lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (gen : ∀ W : Submodule ℂ (complex_coordinate_condition n ℂ), (∀ u, valuation_tuple_equivalent R u → WeightedIrreducibilityBounds R (ρ u) → u ∈ W ∧ ∀ x ∈ W, ad L ℂ u *ᵥ x ∈ W) → ∀ x, x ∈ W) (k : Fin n) :
    WeightedIrreducibilityBounds (F^[5] R) (ρ (Pi.single k 1)) := by
  have b := s.1
  obtain ⟨r, hr⟩ : ∃ r : (Fin n × ι × ι → ℂ) →ₗ[ℂ] complex_coordinate_condition n ℂ →ₗ[ℂ] Matrix ι ι ℂ, ∀ y v p q, r y v p q = ∑ k, v k * y (k, p, q) :=
    ⟨LinearMap.mk₂ ℂ (fun y v => of fun p q => ∑ k, v k * y (k, p, q)) (fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_add, sum_add_distrib])
      (fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_sum, mul_left_comm]) (fun _ _ _ => Matrix.ext fun _ _ => by simp [add_mul, sum_add_distrib])
      fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_sum, mul_assoc], fun _ _ _ _ => rfl⟩
  have r1 : ∀ y k p q, r y (Pi.single k 1) p q = y (k, p, q) := fun y k p q => (hr _ _ _ _).trans (single_one_dotProduct k fun k => y (k, p, q))
  have reindex_sum_matrix : r (fun i => ρ (Pi.single i.1 1) i.2.1 i.2.2) = ρ := (Pi.basisFun ℂ _).ext fun k => Matrix.ext fun p q => by
    rw [Pi.basisFun_apply, r1]
  have derivation_residue_set : ∀ a j v, valuation_tuple_equivalent (F^[a] R) v → WeightedIrreducibilityBounds (F (F^[a] R)) (r (Pi.single j 1) v) := fun a j v h p q => (hr _ _ _ _).symm ▸
    dependent_sum_mul_1 g₀ (contains_special_linear_iterate g₀ b a) ((card_fin n).trans_le (s.2.1.trans (up g₀ R 0 a a.zero_le))) h fun _ => valuation_tuple_single (contains_special_linear_iterate g₀ b a) j _
  refine fun p q => valuation_tuple_of_separation g₀ (contains_special_linear_iterate g₀ b 4) ln (τ := ι) (υ := ι) (x := fun i : Fin n × ι × ι => ρ (Pi.single i.1 1) i.2.1 i.2.2) (by
    simpa using (mul_le_growth_bound_2 g₀ (definable_vector_combination g₀ b) (s.2.1.trans (diagonal_exponent_le_add_one g₀ R)) (mul_le_growth_bound_2 g₀ b ci ci)).trans (up g₀ R 2 4)) (fun y h => funext fun i => ?_) (k, p, q)
  refine (r1 y i.1 i.2.1 i.2.2).symm.trans (congrFun₂ (show r y _ = 0 from gen (LinearMap.ker (r y)) (fun u u1 mem_subfield_of_algebraic_sequence => ⟨h (r.flip u)
    (fun j => (derivation_residue_set 0 j u u1).mono (up g₀ R 1 4)) (show WeightedIrreducibilityBounds _ (r _ u) from reindex_sum_matrix.symm ▸ mem_subfield_of_algebraic_sequence.mono (up g₀ R 0 4)), fun x (z : r y x = 0) => ?_⟩) _) _ _)
  have e : r y ∘ₗ (ad L ℂ u).mulVecLin = (LinearMap.mulLeft ℂ (ρ u) - LinearMap.mulRight ℂ (ρ u)) ∘ₗ r y := (Pi.basisFun ℂ _).ext fun k => by
    have c := ci.trans (diagonal_exponent_le_add_one g₀ R)
    have v := fun j => derivation_residue_set 0 j _ (valuation_tuple_single b k)
    rw [Pi.basisFun_apply]
    exact sub_eq_zero.1 (h (r.flip (ad L ℂ u *ᵥ Pi.single k 1) - (LinearMap.mulLeft ℂ (ρ u) - LinearMap.mulRight ℂ (ρ u)) ∘ₗ
      r.flip (Pi.single k 1)) (fun j => weighted_bounds_subst g₀ (contains_special_linear_iterate g₀ b 3) (derivation_residue_set 2 j _ (valuation_tuple_ad_mul_vec g₀ s u1 (valuation_tuple_single b k))) (weighted_bounds_subst g₀ (contains_special_linear_iterate g₀ b 2)
        (weighted_bounds_mul g₀ (definable_vector_combination g₀ b) c (mem_subfield_of_algebraic_sequence.mono (diagonal_exponent_le_add_one g₀ R)) (v j)) (weighted_bounds_mul g₀ (definable_vector_combination g₀ b) c (v j) (mem_subfield_of_algebraic_sequence.mono (diagonal_exponent_le_add_one g₀ R))))) (by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply, reindex_sum_matrix, lie, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_self]
      exact fun _ _ => zero_is_dependent (blm_100 (contains_special_linear_iterate g₀ b 4))))
  exact (LinearMap.congr_fun e x).trans (by rw [LinearMap.comp_apply, z, map_zero])
variable {E : BoundedLieFiltration} {K : NormalLevelSubgroup E} {β : Matrix ι (Fin m) ℂ} {γ : Matrix (Fin m) ι ℂ} (f : LT.M.DifferentialGeneratingSystem β γ K) (cm : m ≤ R) (sβ : WeightedIrreducibilityBounds R β)
include f cm sβ
omit ci in
theorem scalar_tower_of_partial_relations {c : Matrix (Fin m) υ ℂ} (h : ∀ t, WeightedIrreducibilityBounds R (β.map (K.s t) * c)) : WeightedIrreducibilityBounds (F R) c := fun i q =>
  paired_splitting_comparison g₀ b₀ ln ((Fintype.card_fin m).trans_le cm) (M := of fun (p : Fin K.d × ι) j => K.s p.1 (β p.2 j)) (x := fun j => c j q)
    (fun p j => analytic_polynomial_of_matrix_bounds _ sβ p.2 j) (fun p => h p.1 p.2 q) (fun y z => by
      rw [← one_mulVec y, ← f.gb, sum_mulVec]
      exact sum_eq_zero fun t _ => by
        rw [Matrix.map_mul, ← mulVec_mulVec, show β.map (K.s t) *ᵥ y = 0 from funext fun p => congrFun z (t, p), mulVec_zero]) i
theorem projective_realization_bound {X : InvariantTensorStabilizer → Matrix ι ι ℂ} {c : transform_compatible m ℂ} (q : Q β X c) (s : ∀ σ, WeightedIrreducibilityBounds R (X σ)) : WeightedIrreducibilityBounds (F (F R)) c :=
  scalar_tower_of_partial_relations g₀ (definable_vector_combination g₀ b₀) ln f (cm.trans (diagonal_exponent_le_add_one g₀ R)) (sβ.mono (diagonal_exponent_le_add_one g₀ R)) fun t => (q (K.s t)).symm ▸ weighted_bounds_mul g₀ b₀ ci (s _) (analytic_polynomial_of_matrix_bounds _ sβ)
theorem projective_ratio_power_formula {X : Matrix ι ι ℂ} {c : transform_compatible m ℚ} (s : WeightedIrreducibilityBounds R X) (e : β * com_124 c = X * β) : IteratedIdealBounds (F (F R)) c := fun i j =>
  dependent_of_injective_map (Rat.castHom ℂ) Rat.cast_injective (projective_realization_bound g₀ b₀ ln ci f cm sβ (Q.exists_intermediate_field_with_indep_generators e) (fun σ => analytic_polynomial_of_matrix_bounds σ s) i j)
omit ci in
theorem recursive_weight_bound : WeightedIrreducibilityBounds (F R) γ := fun i j => (K.local_orbit_comparison (.refl ℂ)).elim fun u _ => dependent_of_injective_map (K.s u).toRingHom (K.s u).injective
  (scalar_tower_of_partial_relations g₀ b₀ ln f cm sβ (c := γ.map (K.s u)) (fun t => by
    rw [f.definable_vector_combination]; split_ifs; exacts [weighted_bounds_diagonal_1 b₀ fun _ => eq_one_iff_eventually_eq_one b₀, fun _ _ => zero_is_dependent (blm_100 b₀)]) i j)
omit ln
omit g₀ b₀ ci cm sβ in
theorem norm_map_det_le_factorial_mul_pow [Nonempty ι] : K.d ≤ m := by
  have := congrArg trace f.gb
  simp only [trace_sum, Matrix.map_mul, trace_mul_comm (γ.map _), f.tendsto_of_flat_valuation_transfer, trace_one, sum_const, card_fin, Fintype.card_fin, nsmul_eq_mul] at this
  exact (Nat.le_mul_of_pos_right _ (Fintype.card_pos (α := ι))).trans_eq (by exact_mod_cast this)
theorem exists_rational_lie_transform (h_loc_12205 : WeightedIrreducibilityBounds R γ) (cd : K.d ≤ R) {h_loc_7115 : Matrix ι ι (MvPolynomial (ι × ι) ℤ)} (h_loc_15993 : ∀ p q, PolynomialExpressionBound R (h_loc_7115 p q)) :
    ∃ Ψ : transform_compatible m (MvPolynomial (Fin m × Fin m) ℚ), lie_coordinate_transform (F^[7] R) Ψ ∧ ∀ g X, Q β X g →
    Q β (fun σ => h_loc_7115.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := by
  let b : Matrix ι (Fin m) (MvPolynomial (Fin m × Fin m) E) := of fun p q => .C ⟨_, f.combine_algebra_blocks p q⟩
  let c : Matrix (Fin m) ι (MvPolynomial (Fin m × Fin m) E) := of fun p q => .C ⟨_, f.scaled_observable_preserves_invariant_tensors p q⟩
  let x : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) E) := of fun p q => .X (p, q)
  choose Ψ h using fun p q => K.eval_eq_sum_over_embeddings ((c * h_loc_7115.map (MvPolynomial.aeval fun i => (b * x * c) i.1 i.2) * b) p q)
  refine ⟨of Ψ, fun p q => ?_, fun g X k => ?_⟩
  · have n := mul_le_growth_bound_2 g₀ b₀ cm cm
    have z : ∀ {y : E}, is_dependent_over_set R (y : ℂ) → ZeroFreePolydisc (F R) (C y : MvPolynomial (Fin m × Fin m) E) := fun a =>
      zero_free_polydisc_const (is_dependent_over_set_mono_1 (dependent_of_injective_map (algebraMap E ℂ) Subtype.val_injective a) (diagonal_exponent_le_add_one g₀ R))
    have l := fun j => up g₀ R 0 j j.zero_le
    have l1 := fun j (e : 1 ≤ j) => up g₀ R 1 j e
    have s1 : lie_coordinate_transform (F^[3] R) (b * x * c) := coordinate_bound_mul g₀ (contains_special_linear_iterate g₀ b₀ 2) ((Fintype.card_fin m).trans_le (cm.trans (l 2)))
      (by simpa using n.trans (l1 2 one_le_two)) (coordinate_bound_mul g₀ (definable_vector_combination g₀ b₀) ((Fintype.card_fin m).trans_le (cm.trans (l 1))) (by simpa using n)
        (fun _ _ => z (sβ _ _)) fun _ _ => zero_free_polydisc_variable (blm_100 (definable_vector_combination g₀ b₀)) _) fun _ _ => closed_projective_embedding_mono (z (h_loc_12205 _ _)) (l1 2 one_le_two)
    have s2 : lie_coordinate_transform (F^[4] R) (h_loc_7115.map (aeval fun i => (b * x * c) i.1 i.2)) := fun u v => by
      rw [map_apply, ← aeval_map_algebraMap E]
      exact closed_projective_embedding_mono (zero_free_polydisc_bind_1 (by simpa using n.trans (l1 3 (by omega))) ((Fintype.card_prod ι ι).trans_le ((mul_le_growth_bound_2 g₀ b₀ ci ci).trans
        (l1 3 (by omega)))) (blm_100 (contains_special_linear_iterate g₀ b₀ 3)) (fun i => s1 i.1 i.2) (closed_projective_embedding_mono (zero_free_polydisc_of_coeff_dependent _ ⟨(h_loc_15993 u v).1, fun w =>
          exists_int_eq_coordinate (K := ℤ) ((h_loc_15993 u v).2 w) (blm_100 b₀)⟩) (l 3))) (graded_fraction_bound_2 g₀ (contains_special_linear_iterate g₀ b₀ 3))
    have mul_vec_eq_zero_of_det_ne_zero : lie_coordinate_transform (F^[6] R) (c * h_loc_7115.map (aeval fun i => (b * x * c) i.1 i.2) * b) := coordinate_bound_mul g₀ (contains_special_linear_iterate g₀ b₀ 5) (ci.trans (l 5))
      (by simpa using n.trans (l1 5 (by omega))) (coordinate_bound_mul g₀ (contains_special_linear_iterate g₀ b₀ 4) (ci.trans (l 4)) (by simpa using n.trans (l1 4 (by omega)))
        (fun _ _ => closed_projective_embedding_mono (z (h_loc_12205 _ _)) (l1 4 (by omega))) s2) fun _ _ => closed_projective_embedding_mono (z (sβ _ _)) (l1 5 (by omega))
    refine projective_bound_of_coeff_le (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective ?_
    rw [show map (algebraMap ℚ ℂ) (of Ψ p q) = ∑ t, map ((K.s t).toRingHom.comp (algebraMap E ℂ))
      ((c * h_loc_7115.map (aeval fun i => (b * x * c) i.1 i.2) * b) p q) from MvPolynomial.funext fun v => by
        simp only [map_sum, eval_map]; exact h p q v]
    exact closed_projective_embedding_mono (monomial_sum_bound ((card_fin _).trans_le (cd.trans (l 6))) fun t _ => zero_free_polydisc_of_coeff_dependent _ (mul_vec_eq_zero_of_det_ne_zero p q)) (graded_fraction_bound_2 g₀ (contains_special_linear_iterate g₀ b₀ 6))
  convert f.ex (X := fun σ => h_loc_7115.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) fun σ τ e => by
    rw [f.eval_sum_elim_eq_algebra_map_mul k σ, f.eval_sum_elim_eq_algebra_map_mul k τ, matrix_map_eq_of_agree_on_entries f.combine_algebra_blocks e, matrix_map_eq_of_agree_on_entries f.scaled_observable_preserves_invariant_tensors e]
  refine Matrix.ext fun p q => (h p q _).trans ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  generalize e : MvPolynomial.eval₂Hom ((K.s t).toRingHom.comp (algebraMap E ℂ)) (fun i : Fin m × Fin m => g i.1 i.2) = θ
  have u : b.map θ = β.map (K.s t) ∧ c.map θ = γ.map (K.s t) ∧ x.map θ = g := by
    refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [← e, b, c, x]
  have v : (b * x * c).map θ = X (K.s t) := by rw [Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, u.2.2, ← f.eval_sum_elim_eq_algebra_map_mul k]
  rw [← map_apply (f := θ), Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, ← v]
  generalize b * x * c = y
  rw [show (h_loc_7115.map (MvPolynomial.aeval fun i => y i.1 i.2)).map θ = h_loc_7115.map (MvPolynomial.aeval fun i => y.map θ i.1 i.2) from
    Matrix.ext fun p q => polynomial_intertwine_of_linear θ _ (h_loc_7115 p q)]
omit g₀ b₀ ci f cm sβ
theorem aeval_eq_zero_iff_of_prime_relation (h : domain_vector_condition F G) (ln : intermediate_field_elimination_condition_1 F) : valuation_bound_apply_pair G := by
  have g := h.1
  refine ⟨fun D J E ι _ _ _ _ _ ρ z R U t ⟨⟨b, s, _⟩, _, _, ci, h_loc_11158⟩ a i k => ?_, fun _ _ _ ι _ _ _ _ _ _ m β _ _ _ _ _ M R X c b ci cm sβ s e => ?_⟩
  · have h_loc_15320 : WeightedIrreducibilityBounds R (bounded_affine_hypersurface_realization.valuation_bound_weighted_family U) := weighted_bounds_diagonal_1 b fun p => by
      split_ifs
      exacts [by simpa using exists_int_eq_coordinate (K := ℂ) (c := -1) (by simpa using blm_100 b (k := 1)) (blm_100 b), eq_one_iff_eventually_eq_one b]
    have tt : bounded_affine_hypersurface_realization.valuation_bound_weighted_family U * bounded_affine_hypersurface_realization.valuation_bound_weighted_family U = 1 := (diagonal_mul_diagonal _ _).trans (congrArg diagonal (funext fun p => by split_ifs <;> simp))
    have e : ∀ y p, ((of fun (p : ι × ι) j => ρ (Pi.single j 1) p.1 p.2) *ᵥ y) p = ρ y p.1 p.2 := fun y p => by
      conv_rhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_smul, mulVec, dotProduct, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (y _)]
    obtain ⟨y, u, v⟩ := (ln _ _ _ (of fun (p : ι × ι) j => ρ (Pi.single j 1) p.1 p.2) _ ⊤ (contains_special_linear_iterate g b 2)
      ((Fintype.card_fin _).trans_le (s.1.trans (up g R 0 2))) (fun p j => is_dependent_over_set_mono_1 (h_loc_11158 j p.1 p.2) (up g R 0 2)) (fun p => by
        rw [e, show (fun j => (t j k : ℂ)) = com_124 t *ᵥ Pi.single k 1 from (mulVec_single_one (com_124 t) k).symm, ← mul_one (ρ _), ← tt,
          ← mul_assoc, a]
        exact weighted_bounds_mul g (definable_vector_combination g b) (ci.trans (diagonal_exponent_le_add_one g R)) (weighted_bounds_mul g b ci h_loc_15320 (h_loc_11158 k)) (h_loc_15320.mono (diagonal_exponent_le_add_one g R)) p.1 p.2)).2 (fun j => t j k) rfl
    have := congrFun (z.inj ((fun j => (y j : ℂ)) - fun j => (t j k : ℂ)) fun σ => by
      rw [show σ ∘ _ = (fun j => (y j : ℂ)) - fun j => (t j k : ℂ) from funext fun j => by simp]
      exact Matrix.ext fun p q => (e _ (p, q)).symm.trans (by rw [mulVec_sub, u, sub_self]; rfl)) i
    exact Rat.cast_injective (α := ℂ) (sub_eq_zero.1 this) ▸ is_dependent_over_set_mono_1 (v i) (h.valuation_le_aeval_pow R 3)
  obtain ⟨K, γ, _, _, k⟩ := bounded_affine_hypersurface_realization.S.exists_adic_lifting_threshold M
  exact WeightedIrreducibilityBounds.mono (h.valuation_le_aeval_pow R 2) (projective_ratio_power_formula g b ln ci k.f cm sβ s e)

end PolynomialMethods.prime_finset_condition_6.CoordinateMatrix
