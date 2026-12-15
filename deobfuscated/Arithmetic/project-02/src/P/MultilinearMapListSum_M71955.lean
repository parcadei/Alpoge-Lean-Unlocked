import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 discriminant_error_bound
open scoped NNReal Classical Matrix

namespace tower_valuation_condition

section Value

variable {F : Type} [Field F] (σ : F ≃+* F) (V : ValuationSubring F)

def comap_value_group_map (γ : (V.comap (σ : F →+* F)).ValueGroup) : V.ValueGroup :=
  V.valuation (σ (Function.surjInv (V.comap (σ : F →+* F)).valuation_surjective γ))

theorem valuation_comap_apply (f : F) : comap_value_group_map σ V ((V.comap (σ : F →+* F)).valuation f) = V.valuation (σ f) :=
  (comap_valuation_eq_iff_image_valuation_eq V (σ : F →+* F) _ _).1 (Function.surjInv_eq _ _)

theorem value_group_map_le_iff (a b : (V.comap (σ : F →+* F)).ValueGroup) : comap_value_group_map σ V a ≤ comap_value_group_map σ V b ↔ a ≤ b := by
  obtain ⟨f, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective a
  obtain ⟨g, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective b
  rw [valuation_comap_apply, valuation_comap_apply]
  exact (valuation_comap_le_iff_map_le V (σ : F →+* F) f g).symm

theorem valuation_transform_monotone : Monotone (comap_value_group_map σ V) := fun _ _ h => (value_group_map_le_iff σ V _ _).2 h

theorem value_group_map_eq_iff {a b : (V.comap (σ : F →+* F)).ValueGroup} : comap_value_group_map σ V a = comap_value_group_map σ V b ↔ a = b := by
  simp only [le_antisymm_iff, value_group_map_le_iff]

theorem value_group_map_mul (a b : (V.comap (σ : F →+* F)).ValueGroup) : comap_value_group_map σ V (a * b) = comap_value_group_map σ V a * comap_value_group_map σ V b := by
  obtain ⟨f, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective a
  obtain ⟨g, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective b
  rw [← map_mul, valuation_comap_apply, valuation_comap_apply, valuation_comap_apply, map_mul, map_mul]

theorem valuation_transform_zero_1 : comap_value_group_map σ V 0 = 0 := by
  rw [← (V.comap (σ : F →+* F)).valuation.map_zero, valuation_comap_apply, map_zero, map_zero]

theorem value_group_map_one : comap_value_group_map σ V 1 = 1 := by
  rw [← (V.comap (σ : F →+* F)).valuation.map_one, valuation_comap_apply, map_one, map_one]

theorem value_group_map_pow (a : (V.comap (σ : F →+* F)).ValueGroup) (n : ℕ) : comap_value_group_map σ V (a ^ n) = comap_value_group_map σ V a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, value_group_map_one]
  | succ n ih => rw [pow_succ, value_group_map_mul, ih, pow_succ]

theorem value_group_map_max (a b : (V.comap (σ : F →+* F)).ValueGroup) :
    comap_value_group_map σ V (max a b) = max (comap_value_group_map σ V a) (comap_value_group_map σ V b) :=
  (valuation_transform_monotone σ V).map_max

theorem value_group_map_sup {ι : Type} (s : Finset ι) (g : ι → (V.comap (σ : F →+* F)).ValueGroup) :
    comap_value_group_map σ V (s.sup g) = s.sup fun i => comap_value_group_map σ V (g i) :=
  Finset.apply_sup_eq_sup_comp _ (value_group_map_max σ V) (by simp only [bot_eq_zero, valuation_transform_zero_1])

end Value

section Span

theorem semilinear_image_span {R R' M M' : Type} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R' M'] (f : R → R') (T : M →+ M') (hT : ∀ (c : R) m, T (c • m) = f c • T m)
    (A : Set M) : T '' (Submodule.span R A : Set M) ⊆ Submodule.span R' (T '' A) := by
  rintro _ ⟨m, hm, rfl⟩
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [hT]; exact Submodule.smul_mem _ _ hx

theorem span_image_eq_of_semilinear {R R' M M' : Type} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R' M'] (f : R → R') (T : M →+ M') (hT : ∀ (c : R) m, T (c • m) = f c • T m)
    {A B : Set M} (h : Submodule.span R A = Submodule.span R B) :
    Submodule.span R' (T '' A) = Submodule.span R' (T '' B) := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨a, ha, rfl⟩
    exact semilinear_image_span f T hT B ⟨a, h ▸ Submodule.subset_span ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact semilinear_image_span f T hT A ⟨a, h.symm ▸ Submodule.subset_span ha, rfl⟩

end Span

section Maps

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (j : SemilinearFieldEquiv Ω F F)

def germ_additive_operator (ρ : ℕ) : GermExpressionBound F ρ →+ GermExpressionBound F ρ where
  toFun g := (j.σ ∘ g.1, j.σ g.2)
  map_zero' := by ext <;> simp
  map_add' g g' := by ext <;> simp

def pair_morphism : F × F →+ F × F where
  toFun g := (j.σ g.1, j.σ g.2)
  map_zero' := by ext <;> simp
  map_add' g g' := by ext <;> simp

def coordinatewise_add_hom (τ : Ω ≃+* Ω) (ρ : ℕ) : (Fin ρ → Ω) →+ (Fin ρ → Ω) where
  toFun v := τ ∘ v
  map_zero' := by ext; simp
  map_add' v v' := by ext; simp

def comap_element (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) : V := ⟨j.σ c, ValuationSubring.mem_comap.1 c.2⟩

theorem valuation_matrix_smul {ρ : ℕ} (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) (g : GermExpressionBound F ρ) :
    germ_additive_operator j ρ (c • g) = comap_element j V c • germ_additive_operator j ρ g := by
  ext i <;> simp [germ_additive_operator, comap_element, Algebra.smul_def]

theorem pair_map_smul (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) (g : F × F) :
    pair_morphism j (c • g) = comap_element j V c • pair_morphism j g := by
  ext <;> simp [pair_morphism, comap_element, Algebra.smul_def]

def transport_integer (τ : Ω ≃+* Ω) {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a)) (c : b'.integer) : b.integer :=
  ⟨τ c, by rw [Valuation.mem_integer_iff, ← h]; exact c.2⟩

theorem vector_transport_smul (τ : Ω ≃+* Ω) {ρ : ℕ} {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a)) (c : b'.integer)
    (v : Fin ρ → Ω) : coordinatewise_add_hom τ ρ (c • v) = transport_integer τ h c • coordinatewise_add_hom τ ρ v := by
  ext i; simp [coordinatewise_add_hom, transport_integer, Subring.smul_def]

theorem mem_span_image_iff (τ : Ω ≃+* Ω) {ρ : ℕ} {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a))
    (A : Set (Fin ρ → Ω)) (w : Fin ρ → Ω) :
    τ ∘ w ∈ Submodule.span b.integer ((τ ∘ ·) '' A) ↔ w ∈ Submodule.span b'.integer A := by
  constructor
  · intro hw
    have h' : ∀ a, b a = b' (τ.symm a) := fun a => by rw [h, τ.apply_symm_apply]
    have := semilinear_image_span (transport_integer τ.symm h') (coordinatewise_add_hom τ.symm ρ) (vector_transport_smul τ.symm h') _ ⟨τ ∘ w, hw, rfl⟩
    have e : ∀ v : Fin ρ → Ω, τ.symm ∘ (τ ∘ v) = v := fun v => by ext; simp
    simpa [coordinatewise_add_hom, Set.image_image, e] using this
  · intro hw
    exact semilinear_image_span (transport_integer τ h) (coordinatewise_add_hom τ ρ) (vector_transport_smul τ h) A ⟨w, hw, rfl⟩

end Maps

section h_arg_7915

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}
  {E : Ext Ω F ρ r} {j : SemilinearFieldEquiv Ω F F}

theorem basis_values_map_eq_image (d : Finset (ValuedLinearData Ω F ρ)) :
    (eval_sum_smul_basis (d.image (ValuedLinearData.aeval_preserves_congruence j)) : Set (Fin ρ → Ω)) = (j.τ ∘ ·) '' (eval_sum_smul_basis d : Set (Fin ρ → Ω)) := by
  simp only [eval_sum_smul_basis, Finset.coe_image, Set.image_image]; rfl

theorem integral_family_map_eq_image (d : Finset (ValuedLinearData Ω F ρ)) :
    (integral_and_residue_independent (d.image (ValuedLinearData.aeval_preserves_congruence j)) : Set (GermExpressionBound F ρ)) = germ_additive_operator j ρ '' (integral_and_residue_independent d : Set (GermExpressionBound F ρ)) := by
  simp only [integral_and_residue_independent, Finset.coe_image, Set.image_image]; rfl

theorem mem_chart_reindex_iff {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) (d : Finset (ValuedLinearData Ω F ρ)) (v : Fin ρ → Ω) :
    j.τ ∘ v ∈ exists_ball_differentiable_scaled_chart b (d.image (ValuedLinearData.aeval_preserves_congruence j)) ↔ v ∈ exists_ball_differentiable_scaled_chart b' d := by
  have e : ∀ i : ValuedLinearData Ω F ρ, (ValuedLinearData.aeval_preserves_congruence j i).c • (j.τ ∘ v) = j.τ ∘ (i.c • v) := fun i => by
    ext; simp [ValuedLinearData.aeval_preserves_congruence]
  simp only [exists_ball_differentiable_scaled_chart, Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, e, basis_values_map_eq_image, mem_span_image_iff j.τ h]

theorem chart_eq_image_of_valuation_comp {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) (d : Finset (ValuedLinearData Ω F ρ)) :
    exists_ball_differentiable_scaled_chart b (d.image (ValuedLinearData.aeval_preserves_congruence j)) = (j.τ ∘ ·) '' exists_ball_differentiable_scaled_chart b' d := by
  ext v
  constructor
  · intro wed_100
    have e : j.τ ∘ (j.τ.symm ∘ v) = v := by ext; simp
    refine ⟨j.τ.symm ∘ v, (mem_chart_reindex_iff h d _).1 (by rw [e]; exact wed_100), e⟩
  · rintro ⟨v, wed_100, rfl⟩
    exact (mem_chart_reindex_iff h d v).2 wed_100

theorem dot_product_map_of_fixed (τ : Ω ≃+* Ω) {ι : Type} [Fintype ι] (κ v : ι → Ω) (hκ : ∀ i, τ (κ i) = κ i) :
    κ ⬝ᵥ (τ ∘ v) = τ (κ ⬝ᵥ v) := by
  simp [dotProduct, map_sum, map_mul, hκ]

theorem mul_vec_map_of_fixed (τ : Ω ≃+* Ω) (Ξ : Matrix (Fin r) (Fin ρ) Ω) (h_loc_23822 : ∀ a i, τ (Ξ a i) = Ξ a i)
    (w : Fin ρ → Ω) (a : Fin r) : (Ξ *ᵥ (τ ∘ w)) a = τ ((Ξ *ᵥ w) a) := by
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul, h_loc_23822]

variable (j) in
theorem matrix_extension_value_map (V : ValuationSubring F) (d : Finset (ValuedLinearData Ω F ρ)) :
    exists_injective_matrix_extension (d.image (ValuedLinearData.aeval_preserves_congruence j)) V = comap_value_group_map j.σ V (exists_injective_matrix_extension d (V.comap (j.σ : F →+* F))) := by
  rw [exists_injective_matrix_extension, exists_injective_matrix_extension, value_group_map_sup, Finset.sup_image]
  exact Finset.sup_congr rfl fun i _ => (valuation_comap_apply _ _ _).symm

variable (j) in
theorem theta_data_image (V : ValuationSubring F) (d : Finset (ValuedLinearData Ω F ρ)) :
    exists_combined_theta_data (d.image (ValuedLinearData.aeval_preserves_congruence j)) V = comap_value_group_map j.σ V (exists_combined_theta_data d (V.comap (j.σ : F →+* F))) := by
  rw [exists_combined_theta_data, exists_combined_theta_data, value_group_map_sup, Finset.sup_image]
  exact Finset.sup_congr rfl fun i _ => (valuation_comap_apply _ _ _).symm

theorem multilinear_map_list_sum (hj : E.FunctionFieldFrameBounds L t j) (V : ValuationSubring F) :
    exists_ring_maps_with_nilpotent_images t E V = comap_value_group_map j.σ V (exists_ring_maps_with_nilpotent_images t E (V.comap (j.σ : F →+* F))) := by
  rw [exists_ring_maps_with_nilpotent_images, exists_ring_maps_with_nilpotent_images, value_group_map_pow, value_group_map_max, value_group_map_one, valuation_comap_apply, j.comm, hj.base]

theorem valuation_sup_comap (hj : E.FunctionFieldFrameBounds L t j) (V : ValuationSubring F) :
    E.l.sup V.valuation = comap_value_group_map j.σ V (E.l.sup (V.comap (j.σ : F →+* F)).valuation) := by
  rw [value_group_map_sup]
  exact Finset.sup_congr rfl fun q hq => by rw [valuation_comap_apply, hj.l q hq]

theorem block_entry_formulas (hj : E.FunctionFieldFrameBounds L t j) (V : ValuationSubring F) (i : Fin ρ) :
    E.transfer_derivation_bounds V i = j.σ (E.transfer_derivation_bounds (V.comap (j.σ : F →+* F)) i) := by
  simp only [Ext.transfer_derivation_bounds, ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, hj.x]
  split_ifs <;> simp [hj.h]

theorem trace_realization_comap {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) {V : ValuationSubring F}
    (hV : PolynomialTraceRealization b V) : PolynomialTraceRealization b' (V.comap (j.σ : F →+* F)) := fun a ha => by
  rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
  exact hV _ (h a ▸ ha)

end h_arg_7915

section PhasedCongruenceEquiv

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}
  {E : Ext Ω F ρ r} {j : SemilinearFieldEquiv Ω F F}

theorem semilinear_map_smul_vector {ρ : ℕ} (a : F) (e : Fin ρ → Ω) : germ_additive_operator j ρ (a • up F e) = j.σ a • up F (j.τ ∘ e) := by
  ext i <;> simp [germ_additive_operator, up, j.comm]

theorem small_range_sequence_image (hj : E.FunctionFieldFrameBounds L t j) {n : ℕ} {d : Finset (ValuedLinearData Ω F ρ)} (h : SmallRangeSequence E n d) :
    SmallRangeSequence E n (d.image (ValuedLinearData.aeval_preserves_congruence j)) := by
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, hc⟩ := h.base.1
    exact ⟨_, Finset.mem_image_of_mem _ hi, by simpa [ValuedLinearData.aeval_preserves_congruence] using hc⟩
  · rw [basis_values_map_eq_image, eq_top_iff]
    intro v _
    have hT : ∀ (c : Ω) (m : Fin ρ → Ω), coordinatewise_add_hom j.τ ρ (c • m) = j.τ c • coordinatewise_add_hom j.τ ρ m := fun c m => by
      ext; simp [coordinatewise_add_hom]
    have e : coordinatewise_add_hom j.τ ρ (j.τ.symm ∘ v) = v := by ext; simp [coordinatewise_add_hom]
    exact semilinear_image_span (fun c : Ω => j.τ c) (coordinatewise_add_hom j.τ ρ) hT (eval_sum_smul_basis d : Set (Fin ρ → Ω))
      ⟨j.τ.symm ∘ v, by rw [h.base.2]; trivial, e⟩
  · have hV' : ∀ a, algebraMap Ω F a ∈ V.comap (j.σ : F →+* F) := fun a => by
      rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
      exact hV _
    obtain ⟨h1, h2, h3⟩ := h.sec _ hV'
    refine ⟨?_, ?_, ?_⟩
    · rw [matrix_extension_value_map, valuation_sup_comap hj, ← value_group_map_pow, ← value_group_map_pow, h1]
    · rw [theta_data_image, valuation_sup_comap hj, ← value_group_map_pow, ← value_group_map_pow, h2]
    · intro i hi k
      obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hi
      have := (value_group_map_le_iff j.σ V _ _).2 (h3 i₀ hi₀ k)
      rw [valuation_comap_apply, ← matrix_extension_value_map] at this
      simpa [ValuedLinearData.aeval_preserves_congruence, block_entry_formulas hj V k, map_sub, map_mul] using this

theorem invariant_pair_approximation_image_1 (hj : E.FunctionFieldFrameBounds L t j) {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a))
    {d : Finset (ValuedLinearData Ω F ρ)} {V : ValuationSubring F} (hF : InvariantPairApproximation t E b' d (V.comap (j.σ : F →+* F))) :
    InvariantPairApproximation t E b (d.image (ValuedLinearData.aeval_preserves_congruence j)) V := by
  obtain ⟨u, x, s, hu, hx, hs, hvu, hxV, ⟨p, hp, ⟨c, p₀, hp₀, rfl⟩, w, commuting_matrix_polynomial_relation⟩, heq⟩ := hF
  refine ⟨j.σ u, j.σ x, j.σ s, by simpa using hu, by simpa using hx, by simpa using hs, ?_,
    ValuationSubring.mem_comap.1 hxV, ⟨j.τ ∘ (c • p₀), (mem_chart_reindex_iff h d _).2 hp,
      ⟨j.τ c, j.τ ∘ p₀, by rw [basis_values_map_eq_image]; exact ⟨p₀, hp₀, rfl⟩, by ext; simp⟩, j.σ ∘ w, ?_⟩, ?_⟩
  · rw [← valuation_comap_apply, hvu, matrix_extension_value_map]
  · rw [integral_family_map_eq_image, span_image_eq_of_semilinear (comap_element j V) (germ_additive_operator j ρ) (valuation_matrix_smul j V) commuting_matrix_polynomial_relation, Set.image_union, Set.image_insert_eq,
      Set.image_singleton, Set.image_image, chart_eq_image_of_valuation_comp h d, Set.image_image]
    simp only [semilinear_map_smul_vector, map_div₀]
    rfl
  · have := congrArg (comap_value_group_map j.σ V) heq
    rw [value_group_map_mul, value_group_map_mul, value_group_map_pow, value_group_map_pow, valuation_comap_apply, valuation_comap_apply, ← multilinear_map_list_sum hj, ← valuation_sup_comap hj, map_mul] at this
    exact this

theorem adjoint_representation_transport (hj : E.FunctionFieldFrameBounds L t j) (g : GermExpressionBound F ρ) : lie_representation_of_adjoint_generation E.κ (germ_additive_operator j ρ g) = pair_morphism j (lie_representation_of_adjoint_generation E.κ g) := by
  ext <;> simp [lie_representation_of_adjoint_generation, germ_additive_operator, pair_morphism, map_sum, Algebra.smul_def, j.comm, hj.κ]

theorem coordinate_derivative_smul_equivariant (hj : E.FunctionFieldFrameBounds L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) (s f : F) :
    pair_morphism j (s • det_linear_evaluations_eq_det_mul_det E.a E.X.D f) = j.σ s • det_linear_evaluations_eq_det_mul_det E.a E.X.D (j.σ f) := by
  ext <;> simp [pair_morphism, det_linear_evaluations_eq_det_mul_det, hj.a, hD, map_div₀]

theorem valuation_submodule_condition_image (hj : E.FunctionFieldFrameBounds L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) {d : Finset (ValuedLinearData Ω F ρ)}
    {V : ValuationSubring F} (hL : adjoint_mem_span_coordinate_derivatives E d (V.comap (j.σ : F →+* F))) : adjoint_mem_span_coordinate_derivatives E (d.image (ValuedLinearData.aeval_preserves_congruence j)) V := by
  intro i hi
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hi
  have h1 := semilinear_image_span (comap_element j V) (pair_morphism j) (pair_map_smul j V) _ ⟨_, hL i₀ hi₀, rfl⟩
  have e : (ValuedLinearData.aeval_preserves_congruence j i₀).g = germ_additive_operator j ρ i₀.g := rfl
  rw [e, adjoint_representation_transport hj]
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨ω, ⟨i', hi', i'', hi'', rfl⟩, rfl⟩
  exact ⟨_, Finset.mem_image_of_mem _ hi', _, Finset.mem_image_of_mem _ hi'', coordinate_derivative_smul_equivariant hj hD _ _⟩

theorem singular_etale_chart_image (hj : E.FunctionFieldFrameBounds L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) {b b' : AbsoluteValueExtensionPoint L t}
    (hm : b.TranslatedFrame j.τ b') {n : ℕ} {d : Finset (ValuedLinearData Ω F ρ)} (hF : CommonFormallyEtaleHypersurfaceChart L t E n b'.1 d) :
    CommonFormallyEtaleHypersurfaceChart L t E n b.1 (d.image (ValuedLinearData.aeval_preserves_congruence j)) := by
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  refine ⟨small_range_sequence_image hj hF.adm, fun V hV => invariant_pair_approximation_image_1 hj h (hF.exists_integral_tuple_of_valuation_bound _ (trace_realization_comap h hV)),
    fun V hV => valuation_submodule_condition_image hj hD (hF.log _ (trace_realization_comap h hV)), ?_⟩
  obtain ⟨c, hc⟩ := hF.valuation_matrix_eq
  refine ⟨c, ?_⟩
  rw [chart_eq_image_of_valuation_comp h]
  rintro _ ⟨v, wed_100, rfl⟩
  have := hc v wed_100
  rw [h, map_mul, map_sub, hj.base, hj.const, ← dot_product_map_of_fixed j.τ _ _ hj.κ] at this
  exact this

theorem translated_frame_preserves_bound (hj : E.FunctionFieldFrameBounds L t j) {b b' : AbsoluteValueExtensionPoint L t} (hm : b.TranslatedFrame j.τ b') {d : Finset (ValuedLinearData Ω F ρ)}
    {z y : ℝ} (hP : valuation_comparison_relation E b'.1 d z y) : valuation_comparison_relation E b.1 (d.image (ValuedLinearData.aeval_preserves_congruence j)) z y := by
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  obtain ⟨m, m', h1, h2, h3, h4⟩ := hP
  have dif_105 : ∀ M : Matrix (Fin ρ) (Fin ρ) Ω, (M.map j.τ).det = j.τ M.det := fun M => by
    rw [RingEquiv.map_det]; rfl
  refine ⟨m.map j.τ, m'.map j.τ, ?_, fun k => ⟨(mem_chart_reindex_iff h d _).2 (h2 k).1, fun a => ?_⟩, ?_, ?_⟩
  · rw [chart_eq_image_of_valuation_comp h]
    rintro _ ⟨v, wed_100, rfl⟩
    have : Set.range (m.map j.τ) = (j.τ ∘ ·) '' Set.range m := by
      ext w
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨m k, ⟨k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
    rw [this, mem_span_image_iff j.τ h]
    exact h1 v wed_100
  · have e : m'.map j.τ k = j.τ ∘ m' k := rfl
    rw [e, mul_vec_map_of_fixed j.τ E.Ξ hj.Ξ, ← h]
    exact (h2 k).2 a
  · rw [dif_105]
    exact (map_ne_zero _).2 h3
  · rw [dif_105, dif_105, ← h, ← h]
    exact h4

end PhasedCongruenceEquiv

end tower_valuation_condition

open tower_valuation_condition in
theorem valuation_matrix_comparison : valuation_lifting_property_1 := by
  intro k L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ j hj b b' n d hm
  have hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f) := (k.form.submodule_valuation_condition_1 Ω F E.X j hj.x).1
  exact ⟨singular_etale_chart_image hj hD hm, fun z y hP => translated_frame_preserves_bound hj hm hP⟩

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
