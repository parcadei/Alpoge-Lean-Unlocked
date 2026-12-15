import P.ExistsRingMapsWithNilpotentImages_M58304
import P.AbsoluteValueValuationConditionHolds_M36025

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.rational_matrix_bound
open SiegelGeometry.scalar_extension_condition_1 MvPolynomial
open PolynomialMatrix_4 (ContainsSpecialLinear_1 exists_ring_maps_with_nilpotent_images Le)
variable {ι σ τ γ ν F A : Type} [Field F] [CommRing A]

abbrev WeightedIrreducibilityBounds (Y : ℕ) (f : MvPolynomial ι ℤ) : Prop := ClosedProjectiveEmbedding f Y (2 ^ Y)
def exists_monic_division_degree_bound [Fintype ι] (z v : ι → A) (f : MvPolynomial ι ℤ) : A := ∑ l, v l * aeval z (pderiv l f)
def bounded_evaluation_submodule [Fintype ι] (Y : ℕ) (z : ι → F) : Submodule F (ι → F) where
  carrier := {v | ∀ f, WeightedIrreducibilityBounds Y f → aeval z f = 0 → exists_monic_division_degree_bound z v f = 0}
  add_mem' a b f h e := by
    have := congrArg₂ (· + ·) (a f h e) (b f h e)
    simpa only [exists_monic_division_degree_bound, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_zero] using this
  zero_mem' f _ _ := by simp [exists_monic_division_degree_bound]
  smul_mem' c v a f h e := by
    have := congrArg (c * ·) (a f h e)
    simpa only [exists_monic_division_degree_bound, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, mul_zero] using this
def bounded_evaluation_span [Fintype γ] [Fintype ν] (Y : ℕ) (κ : γ → F) (x : ν → F) : Submodule F (ν → F) := (bounded_evaluation_submodule Y (Sum.elim κ x)).comap
  (⟨⟨Sum.elim 0, fun _ _ => funext (Sum.rec (fun _ => (add_zero _).symm) fun _ => rfl)⟩,
    fun c _ => funext (Sum.rec (fun _ => (mul_zero c).symm) fun _ => rfl)⟩ : (ν → F) →ₗ[F] γ ⊕ ν → F)
theorem mem_span_iff_zero_extension [Fintype γ] [Fintype ν] {Y : ℕ} {κ : γ → F} {x v : ν → F} :
    v ∈ bounded_evaluation_span Y κ x ↔ Sum.elim (0 : γ → F) v ∈ bounded_evaluation_submodule Y (Sum.elim κ x) := Iff.rfl
def Stab (X Z : ℕ) (z : ι → F) : Prop := ∀ (σ : Type) (I : σ → ι), Indep (z ∘ I) X → Indep (z ∘ I) Z
structure RationalBoxApproximation [Fintype ι] (X Y : ℕ) (z : ι → F) : Prop where
  exi_138 : ContainsSpecialLinear_1 X
  card : Fintype.card ι ≤ X
  le : exists_ring_maps_with_nilpotent_images 4 X ≤ Y
  trace_span_of_paired_scalars : Stab X (exists_ring_maps_with_nilpotent_images 40 Y) z

theorem WeightedIrreducibilityBounds.mono {Y Y' : ℕ} {f : MvPolynomial ι ℤ} (h : WeightedIrreducibilityBounds Y f) (l : Y ≤ Y') : WeightedIrreducibilityBounds Y' f :=
  ClosedProjectiveEmbedding.mono h l (pow_le_pow_right₀ one_le_two l)
theorem zero_free_polydisc_rename {D : ℕ} {B : ℝ} {f : MvPolynomial σ ℤ} (h : ClosedProjectiveEmbedding f D B) (e : σ → τ) : ClosedProjectiveEmbedding (rename e f) D B :=
  fun t ρ h1 h2 => by rw [aeval_rename]; exact h _ ρ h1 fun i => h2 _
theorem weighted_bounds_subst (i j : ι) : WeightedIrreducibilityBounds 1 (X i - X j) := ((ClosedProjectiveEmbedding.X i).fg_adjoin_and_is_transcendence_basis (ClosedProjectiveEmbedding.X j)).mono le_rfl (by norm_num)

section
variable [Fintype ι] {z v : ι → A} {Y Y' : ℕ}
theorem coefficient_derivative_c (a : ℤ) : exists_monic_division_degree_bound z v (C a) = 0 := by simp only [exists_monic_division_degree_bound, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
theorem coordinate_vanishes_on_variable (i : ι) : exists_monic_division_degree_bound z v (X i) = v i := by
  classical
  rw [exists_monic_division_degree_bound, Finset.sum_eq_single i (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp
theorem eventually_transform_add_1 (f g : MvPolynomial ι ℤ) : exists_monic_division_degree_bound z v (f + g) = exists_monic_division_degree_bound z v f + exists_monic_division_degree_bound z v g := by
  simp only [exists_monic_division_degree_bound, map_add, mul_add, Finset.sum_add_distrib]
theorem homogeneous_derivative_sub_smul (f g : MvPolynomial ι ℤ) : exists_monic_division_degree_bound z v (f - g) = exists_monic_division_degree_bound z v f - exists_monic_division_degree_bound z v g := by
  simp only [exists_monic_division_degree_bound, map_sub, mul_sub, Finset.sum_sub_distrib]
theorem deriv_mul_eventually (f g : MvPolynomial ι ℤ) : exists_monic_division_degree_bound z v (f * g) = aeval z f * exists_monic_division_degree_bound z v g + aeval z g * exists_monic_division_degree_bound z v f := by
  simp only [exists_monic_division_degree_bound, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_left_comm]
theorem evaluation_finset_sum {α : Type} (s : Finset α) (f : α → MvPolynomial ι ℤ) : exists_monic_division_degree_bound z v (∑ a ∈ s, f a) = ∑ a ∈ s, exists_monic_division_degree_bound z v (f a) := by
  simp only [exists_monic_division_degree_bound, map_sum, Finset.mul_sum]; exact Finset.sum_comm
theorem polynomial_directional_chain_rule [Fintype τ] (G : τ → MvPolynomial ι ℤ) (f : MvPolynomial τ ℤ) :
    exists_monic_division_degree_bound z v (aeval G f) = exists_monic_division_degree_bound (fun j => aeval z (G j)) (fun j => exists_monic_division_degree_bound z v (G j)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C, coefficient_derivative_c]; exact coefficient_derivative_c a
  | add p q hp hq => rw [map_add, eventually_transform_add_1, eventually_transform_add_1, hp, hq]
  | mul_X p i hp => rw [map_mul, deriv_mul_eventually, deriv_mul_eventually, hp, aeval_X, aeval_X, coordinate_vanishes_on_variable, comp_aeval_apply]
theorem directional_eval_rename_2 [Fintype τ] (e : τ → ι) (f : MvPolynomial τ ℤ) : exists_monic_division_degree_bound z v (rename e f) = exists_monic_division_degree_bound (z ∘ e) (v ∘ e) f := by
  rw [rename_eq_aeval, polynomial_directional_chain_rule]
  simp only [Function.comp_def, aeval_X, coordinate_vanishes_on_variable]
theorem map_monic_division {B : Type} [CommRing B] (φ : A →+* B) (f : MvPolynomial ι ℤ) : φ (aeval z f) = aeval (φ ∘ z) f ∧
    φ (exists_monic_division_degree_bound z v f) = exists_monic_division_degree_bound (φ ∘ z) (φ ∘ v) f := by
  have : ∀ f : MvPolynomial ι ℤ, φ (aeval z f) = aeval (φ ∘ z) f := comp_aeval_apply z φ.toIntAlgHom
  exact ⟨this f, by simp only [exists_monic_division_degree_bound, map_sum, map_mul, this, Function.comp_apply]⟩
theorem aeval_monic_division (𝒟 : ι → MvPolynomial ι ℤ) (f : MvPolynomial ι ℤ) : aeval z (exists_monic_division_degree_bound X 𝒟 f) = exists_monic_division_degree_bound z (fun l => aeval z (𝒟 l)) f :=
  (map_monic_division (aeval z : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom f).2.trans (congrArg (exists_monic_division_degree_bound · _ f) (funext (aeval_X z)))
theorem directional_derivative_eq_sum_3 (𝒟 : ι → MvPolynomial ι ℤ) (f : MvPolynomial ι ℤ) : exists_monic_division_degree_bound X 𝒟 f = ∑ l, 𝒟 l * pderiv l f :=
  Finset.sum_congr rfl fun l _ => congrArg _ (by
    convert aeval_X_left_apply (pderiv l f) <;> exact Subsingleton.elim _ _)
variable {z v : ι → F}
theorem finite_submodule_antitone (l : Y ≤ Y') : bounded_evaluation_submodule Y' z ≤ bounded_evaluation_submodule Y z := fun _ h f s => h f (s.mono l)
theorem mem_coordinate_space_comp [Fintype τ] (h : v ∈ bounded_evaluation_submodule Y z) (e : τ → ι) : v ∘ e ∈ bounded_evaluation_submodule Y (z ∘ e) := fun f s h0 => by
  rw [← directional_eval_rename_2]; exact h _ (zero_free_polydisc_rename s e) (by rwa [aeval_rename])
end
theorem comp_mem_evaluation_span {γ' ν' : Type} [Fintype γ] [Fintype ν] [Fintype γ'] [Fintype ν'] {Y Y' : ℕ} {κ : γ → F} {κ' : γ' → F}
    {x v : ν' → F} (h : v ∈ bounded_evaluation_span Y' κ' x) (l : Y ≤ Y') (hκ : Set.range κ ⊆ Set.range κ') (e : ν → ν') :
    v ∘ e ∈ bounded_evaluation_span Y κ (x ∘ e) := by
  choose b hb using fun i => hκ ⟨i, rfl⟩
  have := mem_coordinate_space_comp (finite_submodule_antitone l (mem_span_iff_zero_extension.1 h)) (Sum.map b e)
  rw [Sum.elim_comp_map, Sum.elim_comp_map, show κ' ∘ b = κ from funext hb] at this
  exact this

theorem indep_of_le {t : σ → F} {X Z : ℕ} (h : Indep t Z) (l : X ≤ Z) : Indep t X := fun f s => h f (WeightedIrreducibilityBounds.mono s l)
theorem indep_comp_injective {t : σ → F} {X : ℕ} (h : Indep t X) {e : τ → σ} (he : Function.Injective e) : Indep (t ∘ e) X :=
  fun f s h0 => rename_injective e he ((h _ (zero_free_polydisc_rename s e) (by rwa [aeval_rename])).trans (map_zero _).symm)
theorem indep_congr_1 {t t' : σ → F} {X : ℕ} (h : Indep t X) (e : ∀ i, t' i = t i) : Indep t' X := funext e ▸ h
theorem injective_of_indep_comp {z : ι → F} {I : σ → ι} {X : ℕ} (h : Indep (z ∘ I) X) (l : 1 ≤ X) : Function.Injective I :=
  fun i j e => X_injective (sub_eq_zero.1 (h _ ((weighted_bounds_subst i j).mono l) (by simp [e])))
theorem Stab.comp {z : ι → F} {X Z : ℕ} (h : Stab X Z z) (e : τ → ι) : Stab X Z (z ∘ e) := fun σ I => h σ (e ∘ I)
theorem RationalBoxApproximation.comp [Fintype ι] [Fintype τ] {z : ι → F} {X Y : ℕ} (h : RationalBoxApproximation X Y z) (e : τ → ι) (l : Fintype.card τ ≤ X) :
    RationalBoxApproximation X Y (z ∘ e) := ⟨h.exi_138, l, h.le, h.trace_span_of_paired_scalars.comp e⟩
theorem RationalBoxApproximation.mono [Fintype ι] {z : ι → F} {X Y Y' : ℕ} (h : RationalBoxApproximation X Y z) (l : exists_ring_maps_with_nilpotent_images 4 X ≤ Y') (l' : Y' ≤ Y) : RationalBoxApproximation X Y' z :=
  ⟨h.exi_138, h.card, l, fun σ I a => indep_of_le (h.trace_span_of_paired_scalars σ I a) (PolynomialMatrix_4.matrix_diff_mono 40 l')⟩

theorem stab_of_indep_imp {z : ι → F} {X Z : ℕ} (l : 1 ≤ X)
    (h : ∀ s : Set ι, Indep (z ∘ (Subtype.val : s → ι)) X → Indep (z ∘ (Subtype.val : s → ι)) Z) : Stab X Z z := by
  intro σ I hI
  have inj := injective_of_indep_comp hI l
  have e : z ∘ (Subtype.val : Set.range I → ι) = (z ∘ I) ∘ (Equiv.ofInjective I inj).symm :=
    funext fun x => congrArg z (Equiv.apply_ofInjective_symm inj x).symm
  have := h (Set.range I) (by rw [e]; exact indep_comp_injective hI (Equiv.injective _))
  exact indep_congr_1 (indep_comp_injective this (Equiv.ofInjective I inj).injective) fun _ => rfl

theorem trace_span_of_paired_scalars [Fintype ι] (z : ι → F) (a : ℕ) {P : ℕ} (hP : 1 ≤ P) :
    ∃ X, P ≤ X ∧ X ≤ exists_ring_maps_with_nilpotent_images (a * 2 ^ Fintype.card ι) P ∧ Stab X (exists_ring_maps_with_nilpotent_images a X) z := by
  classical
  by_contra hn
  obtain ⟨A, mem⟩ : ∃ A : ℕ → Finset (Set ι), ∀ n s, s ∈ A n ↔ Indep (z ∘ (Subtype.val : s → ι)) (exists_ring_maps_with_nilpotent_images (a * n) P) :=
    ⟨fun n => Finset.univ.filter fun s => Indep (z ∘ (Subtype.val : s → ι)) (exists_ring_maps_with_nilpotent_images (a * n) P), fun n s => by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]⟩
  have key : ∀ n ≤ 2 ^ Fintype.card ι + 1, (A n).card + n ≤ 2 ^ Fintype.card ι := fun n => by
    induction n with
    | zero => exact fun _ => (Finset.card_le_univ _).trans_eq Fintype.card_set
    | succ n ih =>
      intro h
      have e : exists_ring_maps_with_nilpotent_images (a * (n + 1)) P = exists_ring_maps_with_nilpotent_images a (exists_ring_maps_with_nilpotent_images (a * n) P) := by rw [PolynomialMatrix_4.map_polynomial_map, mul_add, mul_one, add_comm]
      have : (A (n + 1)).card < (A n).card := by
        refine Finset.card_lt_card ⟨fun s hs => (mem _ _).2 (indep_of_le ((mem _ _).1 hs) ((PolynomialMatrix_4.term_le_fibre_bound _ _).trans e.ge)),
          fun sub => hn ⟨_, PolynomialMatrix_4.term_le_fibre_bound (a * n) P, PolynomialMatrix_4.refinement_mono_left (Nat.mul_le_mul_left a (by omega)) P, ?_⟩⟩
        rw [← e]
        exact stab_of_indep_imp (hP.trans (PolynomialMatrix_4.term_le_fibre_bound _ _)) fun s hs => (mem _ _).1 (sub ((mem _ _).2 hs))
      have := ih (by omega)
      omega
  have := key _ le_rfl
  omega

theorem optional_place_transition [Fintype ι] (z : ι → F) (a : ℕ) {P : ℕ} (hP : ContainsSpecialLinear_1 P) (l : Fintype.card ι ≤ P) :
    ∃ X, P ≤ X ∧ X ≤ exists_ring_maps_with_nilpotent_images ((44 + a) * 2 ^ Fintype.card ι) P ∧ RationalBoxApproximation X (exists_ring_maps_with_nilpotent_images (4 + a) X) z := by
  obtain ⟨X, h1, h2, h3⟩ := trace_span_of_paired_scalars z (44 + a) (le_trans (by norm_num) hP)
  exact ⟨X, h1, h2, hP.mono h1, l.trans h1, PolynomialMatrix_4.refinement_mono_left (Nat.le_add_right 4 a) X, by
    rwa [PolynomialMatrix_4.map_polynomial_map, ← add_assoc]⟩

def option_elim_comp_1 (I : σ → ι) (j : ι) : Option σ → ι := fun o => o.elim j I
structure ScaledLaurentMonomialData (X Z : ℕ) (z : ι → F) (I : σ → ι) (P : ι → MvPolynomial (Option σ) ℤ) : Prop where
  ind : Indep (z ∘ I) Z
  sz : ∀ j, WeightedIrreducibilityBounds X (P j)
  root : ∀ j, aeval (z ∘ option_elim_comp_1 I j) (P j) = 0
  sep : ∀ j, aeval (z ∘ option_elim_comp_1 I j) (pderiv none (P j)) ≠ 0
  free : ∀ s, P (I s) = MvPolynomial.X none - MvPolynomial.X (some s)

abbrev U (f : MvPolynomial (Option σ) ℤ) : Polynomial (MvPolynomial σ ℤ) := optionEquivLeft ℤ σ f
theorem aeval_option_eq_eval_extra_variable (x : Option σ → F) (f : MvPolynomial (Option σ) ℤ) : aeval x f = (U f).eval₂ (eval_int_mv_polynomial (x ∘ some)) (x none) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [U, optionEquivLeft_C, Polynomial.eval₂_C, eval_int_eq_aeval, aeval_C, aeval_C]
  | add p q hp hq => rw [U, map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [U, map_mul, map_mul, Polynomial.eval₂_mul, hp]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
theorem univariate_pderiv_none (f : MvPolynomial (Option σ) ℤ) : U (pderiv none f) = Polynomial.derivative (U f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [U, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [U, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Polynomial.derivative_mul] at hp ⊢
    rw [hp]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some, mul_comm, add_comm]
theorem projective_embedding_coeff {f : MvPolynomial (Option σ) ℤ} {D : ℕ} {B : ℝ} (h : ClosedProjectiveEmbedding f D B) (k : ℕ) : ClosedProjectiveEmbedding ((U f).coeff k) D B :=
  fun t ρ h1 h2 => by
    rw [← eval_int_eq_aeval, ← Polynomial.coeff_map]
    refine norm_coeff_le_of_unit_circle _ (fun V hV => ?_) k
    rw [Polynomial.eval_map]
    exact (congrArg norm (aeval_option_eq_eval_extra_variable (fun o => o.elim V t) f)).symm.trans_le (h _ ρ h1 (Option.rec (hV.trans_le h1) h2))
theorem nat_degree_le_of_embedding [Fintype σ] {f : MvPolynomial (Option σ) ℤ} {D : ℕ} {B : ℝ} (h : ClosedProjectiveEmbedding f D B) : (U f).natDegree ≤ D :=
  ((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree f none)).trans (level_subgroup.analytic_composition_bound _ f D B h).1

theorem alg_hom_eq_of_separable_pow [Fintype σ] [CharZero F] {x : Option σ → F} {X : ℕ} (h : Indep (x ∘ some) X) (hn : ¬ Indep x X) :
    ∃ P, WeightedIrreducibilityBounds (X + X * X) P ∧ aeval x P = 0 ∧ aeval x (pderiv none P) ≠ 0 := by
  classical
  simp only [Indep, not_forall] at hn
  obtain ⟨f, s, h0, pair_eq_code_of_equality⟩ := hn
  have e : ∀ k, U ((pderiv none)^[k] f) = Polynomial.derivative^[k] (U f) ∧ ClosedProjectiveEmbedding ((pderiv none)^[k] f) X (2 ^ (X + k * X)) :=
    fun k => by
      induction k with
      | zero => exact ⟨rfl, by simpa using s⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', univariate_pderiv_none, ih.1]
        exact ⟨rfl, ((level_subgroup.projection_eq_of_bracket_eq_zero _ _ _ _ none).1 ih.2).mono le_rfl (le_of_eq (by ring))⟩
  have top : aeval x ((pderiv none)^[(U f).natDegree] f) ≠ 0 := by
    rw [aeval_option_eq_eval_extra_variable, (e _).1, Polynomial.eq_C_of_natDegree_le_zero ((Polynomial.natDegree_iterate_derivative _ _).trans_eq
      (Nat.sub_self _)), Polynomial.eval₂_C, Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul, map_mul, map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) fun a =>
      Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2 pair_eq_code_of_equality) (h _ (projective_embedding_coeff s _) a)
  have ex : ∃ k, aeval x ((pderiv none)^[k] f) ≠ 0 := ⟨_, top⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun a => Nat.find_spec ex (by rw [a]; exact h0)
  have l := (Nat.find_min' ex top).trans (nat_degree_le_of_embedding s)
  refine ⟨_, (e k).2.mono (Nat.le_add_right _ _) (pow_le_pow_right₀ one_le_two (Nat.add_le_add_left
    (Nat.mul_le_mul_right X (by omega)) X)), not_not.1 (Nat.find_min ex (by omega)), ?_⟩
  have := Nat.find_spec ex
  rwa [hk, Function.iterate_succ_apply'] at this

variable [CharZero F] [Fintype ι] {z : ι → F} {X Z : ℕ}

omit [Fintype ι] in
theorem exists_differential_valuation_family [Fintype σ] (h : Stab X Z z) (l : 1 ≤ X) {I : σ → ι} (hI : Indep (z ∘ I) X)
    (hm : ∀ j, ¬ Indep (z ∘ option_elim_comp_1 I j) X) : ∃ P, ScaledLaurentMonomialData (X + X * X) Z z I P := by
  have : ∀ j, ∃ P, (WeightedIrreducibilityBounds (X + X * X) P ∧ aeval (z ∘ option_elim_comp_1 I j) P = 0 ∧ aeval (z ∘ option_elim_comp_1 I j) (pderiv none P) ≠ 0) ∧
      ∀ s, I s = j → P = MvPolynomial.X none - MvPolynomial.X (some s) := fun j => by
    classical
    by_cases a : ∃ s, I s = j
    · obtain ⟨s, rfl⟩ := a
      exact ⟨_, ⟨(weighted_bounds_subst none (some s)).mono (by omega), by simp [option_elim_comp_1], by simp⟩, fun s' e => by rw [injective_of_indep_comp hI l e]⟩
    · exact (alg_hom_eq_of_separable_pow (x := z ∘ option_elim_comp_1 I j) hI (hm j)).imp fun P b => ⟨b, fun s e => absurd ⟨s, e⟩ a⟩
  choose P a b using this
  exact ⟨P, h σ I hI, fun j => (a j).1, fun j => (a j).2.1, fun j => (a j).2.2, fun s => b _ s rfl⟩

omit [CharZero F] in
theorem ext (l : 1 ≤ X) {I : σ → ι} (hI : Indep (z ∘ I) X) : ∃ (n : ℕ) (J : Fin n → ι),
    Indep (z ∘ Sum.elim J I) X ∧ ∀ j, ¬ Indep (z ∘ option_elim_comp_1 (Sum.elim J I) j) X := by
  have norm_sq_mul_pow_le_sum_of_squares : BddAbove {n | ∃ J : Fin n → ι, Indep (z ∘ Sum.elim J I) X} := ⟨Fintype.card ι, fun n ⟨J, h⟩ => by
    simpa using Fintype.card_le_of_injective _ ((injective_of_indep_comp h l).comp Sum.inl_injective)⟩
  have ne : 0 ∈ {n | ∃ J : Fin n → ι, Indep (z ∘ Sum.elim J I) X} := ⟨Fin.elim0, by
    convert indep_comp_injective hI (Equiv.emptySum (Fin 0) σ).injective using 1
    exact funext (Sum.rec (fun i => i.elim0) fun _ => rfl)⟩
  obtain ⟨J, blo_104⟩ := Nat.sSup_mem ⟨0, ne⟩ norm_sq_mul_pow_le_sum_of_squares
  refine ⟨_, J, blo_104, fun j h => Nat.not_succ_le_self _ (le_csSup norm_sq_mul_pow_le_sum_of_squares ⟨Fin.cons j J, ?_⟩)⟩
  convert indep_comp_injective h (e := Sum.elim (Fin.cases none (some ∘ .inl)) (some ∘ .inr))
    (Function.LeftInverse.injective (g := fun o => o.elim (.inl 0) (Sum.map Fin.succ id))
      (Sum.rec (Fin.cases rfl fun _ => rfl) fun _ => rfl)) using 1
  exact funext (Sum.rec (Fin.cases rfl fun _ => rfl) fun _ => rfl)

theorem exists_curve_derivation_bound [Fintype γ] (h : Stab X Z z) (l : 1 ≤ X) (l' : X ≤ Z) (c : γ → ι) : ∃ (ρ n : ℕ) (J : Fin ρ → ι)
    (I : Fin n → γ) (P : _) (Q : _), ScaledLaurentMonomialData (X + X * X) Z z (Sum.elim J (c ∘ I)) P ∧ ScaledLaurentMonomialData (X + X * X) Z (z ∘ c) I Q := by
  obtain ⟨n, I, a, b⟩ := ext (z := z ∘ c) (I := Empty.elim) l fun f _ e => by
    rw [eq_C_of_isEmpty f] at e ⊢
    simpa using e
  obtain ⟨Q, hQ⟩ := exists_differential_valuation_family (h.comp c) l (I := I) (indep_congr_1 (indep_comp_injective a Sum.inl_injective) fun _ => rfl) fun j e => b j
    (indep_congr_1 (indep_comp_injective e (Option.map_injective (Equiv.sumEmpty (Fin n) Empty).injective))
      (Option.rec rfl (Sum.rec (fun _ => rfl) fun i => i.elim)))
  obtain ⟨ρ, J, a, b⟩ := ext (z := z) (I := c ∘ I) l (indep_congr_1 (indep_of_le hQ.ind l') fun _ => rfl)
  obtain ⟨P, hP⟩ := exists_differential_valuation_family h l a b
  exact ⟨ρ, n, J, I, P, Q, hP, hQ⟩

omit [CharZero F] in
theorem aeval_option_chain_rule [Fintype σ] (v : ι → F) (I : σ → ι) (j : ι) (f : MvPolynomial (Option σ) ℤ) :
    exists_monic_division_degree_bound z v (rename (option_elim_comp_1 I j) f) = v j * aeval (z ∘ option_elim_comp_1 I j) (pderiv none f) +
      ∑ s, v (I s) * aeval (z ∘ option_elim_comp_1 I j) (pderiv (some s) f) := by
  rw [directional_eval_rename_2, exists_monic_division_degree_bound, Fintype.sum_option]; rfl

omit [CharZero F] in
theorem ScaledLaurentMonomialData.lift_unique_of_jacobian [Fintype σ] {I : σ → ι} {P} (h : ScaledLaurentMonomialData X Z z I P) {v : ι → F} (wed_100 : v ∈ bounded_evaluation_submodule X z) (h0 : v ∘ I = 0) : v = 0 :=
  funext fun j => by
    have := wed_100 _ (zero_free_polydisc_rename (h.sz j) (option_elim_comp_1 I j)) (by rw [aeval_rename, h.root])
    rw [aeval_option_chain_rule, Finset.sum_eq_zero fun s _ => mul_eq_zero_of_left (show v (I s) = 0 from congrFun h0 s) _, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (h.sep j)

end differentiable_function_integral_estimate.rational_matrix_bound
