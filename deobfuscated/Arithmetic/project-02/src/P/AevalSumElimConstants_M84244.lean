module
public import P.GeneratingPointEmptySupportIdentity_M81822
public import P.AevalSmulOfIsHomogeneous_M85886
public import P.EvalSpecialise_M02527
public import P.PolynomialSubstitutionChainRule_M56465

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.intermediate_degree_of_valuation_and_extension
open MvPolynomial HomogeneousCoefficientSystem absolute_value_comparison_condition w_arith.AmpleCotangent_1

private theorem exists_independent_generators {E L σ : Type} [Field E] [Field L] [Algebra E L] (Q : MvPolynomial σ L) :
    ∃ (h : ℕ) (l : Fin h → L) (exists_dot_product_eq_1 : Fin h → MvPolynomial σ E), LinearIndependent E l ∧
      ∀ (A : Type) [CommRing A] [Algebra E A] (f : L →+* A), (∀ a : E, f (algebraMap E L a) = algebraMap E A a) →
        ∀ z : σ → A, eval₂ f z Q = ∑ u, f (l u) * aeval z (exists_dot_product_eq_1 u) := by
  classical
  let V : Submodule E L := Submodule.span E (Set.range fun α : Q.support => Q.coeff α)
  haveI : Module.Finite E V := FiniteDimensional.span_of_finite E (Set.finite_range _)
  let add_le_of_power_bounds := Module.finBasis E V
  let l : Fin (Module.finrank E V) → L := fun u => (add_le_of_power_bounds u : L)
  have hl : LinearIndependent E l := add_le_of_power_bounds.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hmem : ∀ α ∈ Q.support, Q.coeff α ∈ V := fun α hα => Submodule.subset_span ⟨⟨α, hα⟩, rfl⟩
  let c : (σ →₀ ℕ) → Fin (Module.finrank E V) → E := fun α u =>
    if h : α ∈ Q.support then add_le_of_power_bounds.repr ⟨Q.coeff α, hmem α h⟩ u else 0
  have h_loc_16179 : ∀ α ∈ Q.support, Q.coeff α = ∑ u, c α u • l u := by
    intro α hα
    have := congrArg Subtype.val (add_le_of_power_bounds.sum_repr ⟨Q.coeff α, hmem α hα⟩)
    rw [Submodule.coe_sum] at this
    simpa only [c, dif_pos hα, Submodule.coe_smul] using this.symm
  refine ⟨_, l, fun u => ∑ α ∈ Q.support, monomial α (c α u), hl, fun A _ _ f hf z => ?_⟩
  conv_lhs => rw [Q.as_sum]
  simp only [eval₂_sum, eval₂_monomial, map_sum, aeval_monomial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [h_loc_16179 α hα, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Algebra.smul_def, map_mul, hf]
  ring

private theorem translation_invariant_of_mem_span {k L σ ι : Type} [CommRing k] [CommRing L] [Algebra k L]
    {ρ : ι → MvPolynomial σ k} {x : σ → L} (h : ∀ i, aeval x (ρ i) = 0) {p : MvPolynomial σ k}
    (hp : p ∈ Ideal.span (Set.range ρ)) : aeval x p = 0 := by
  have hle : Ideal.span (Set.range ρ) ≤ RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] L) :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact RingHom.mem_ker.1 (hle hp)

private theorem aeval_sum_elim_constants {R A B n m : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] (u : n → B) (z : m → A) (P : MvPolynomial (n ⊕ m) R) :
    aeval u (aeval (Sum.elim X fun s => C (z s)) P : MvPolynomial n A) =
      aeval (Sum.elim u fun s => algebraMap A B (z s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply R A B]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem directional_derivative_mul_variable {A L n : Type} [CommRing A] [CommRing L] [Algebra A L] [Fintype n] [DecidableEq n]
    (p : MvPolynomial n A) (i : n) (u v : n → L) :
    ∑ l, aeval u (pderiv l (p * X i)) * v l = aeval u p * v i + u i * ∑ l, aeval u (pderiv l p) * v l := by
  simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · simp [Pi.single_apply, mul_comm]
  · exact Finset.sum_congr rfl fun l _ => by ring

private theorem point_coordinates_common_extension (S : SmoothHomogeneousPresentation) {L K₀ M : Type} [Field L] [Algebra S.E L] [Field K₀]
    [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] [Field M] [Algebra S.E M]
    (i : L →ₐ[S.E] M) (i' : K₀ →ₐ[S.E] M) {o₁ : Fin (S.r + 1)} {W : S.G.FieldValuedPoint K₀} {w : Fin (S.r + 1) → K₀}
    (hW : W.BaseChangeCompatibility w) (hwo : w o₁ = 1) (G : MvPolynomial (Fin (S.r + 1)) L)
    (hG : ∀ (P : S.G.FieldValuedPoint S.E) (z : Fin (S.r + 1) → S.E), P.BaseChangeCompatibility z → z o₁ = 1 →
      eval₂ (RingHom.id L) (fun s => algebraMap S.E L (z s)) G = 0) :
    eval₂ (i : L →+* M) (fun s => i' (w s)) G = 0 := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨h, l, exists_dot_product_eq_1, hl, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := exists_independent_generators (E := S.E) G
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad M (i : L →+* M) (fun a => i.commutes a)]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hQ : ∀ (P : S.G.FieldValuedPoint S.E) (z : Fin (S.r + 1) → S.E), P.BaseChangeCompatibility z → z o₁ = 1 → aeval z (exists_dot_product_eq_1 u) = 0 := by
    intro P z hP hz
    have h1 := parabolic_lie_automorphism_exp_of_nilpotent_ad L (RingHom.id L) (fun _ => rfl) (fun s => algebraMap S.E L (z s))
    rw [hG P z hP hz] at h1
    have h2 : ∑ u, aeval z (exists_dot_product_eq_1 u) • l u = 0 := by
      rw [h1]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hz := intermediate_field_condition_108.aeval_alg_hom_apply (Algebra.ofId S.E L) z (exists_dot_product_eq_1 u)
      simp only [Algebra.ofId_apply] at hz
      rw [Algebra.smul_def, hz, RingHom.id_apply, mul_comm]
    exact (Fintype.linearIndependent_iff.1 hl) _ h2 u
  obtain ⟨q, hq, h_loc_5649⟩ := exists_homogenization_of_total_degree_le (exists_dot_product_eq_1 u) o₁ _ le_rfl
  have wed_100 : ∀ p ∈ (Set.univ : Set (S.G.FieldValuedPoint S.E)), aeval p.1.rep (X o₁ * q) = 0 := by
    intro p _
    by_cases h0 : p.1.rep o₁ = 0
    · simp [h0]
    · have hz : p.BaseChangeCompatibility ((p.1.rep o₁)⁻¹ • p.1.rep) := (FieldValuedPoint.base_change_compatible_rep p).smul (inv_ne_zero h0)
      have h_ne_208 : ((p.1.rep o₁)⁻¹ • p.1.rep) o₁ = 1 := by simp [h0]
      have h1 := hQ p _ hz h_ne_208
      rw [← h_loc_5649 S.E _ h_ne_208] at h1
      have h2 : p.1.rep = p.1.rep o₁ • ((p.1.rep o₁)⁻¹ • p.1.rep) := by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
      rw [map_mul, h2, intermediate_field_condition_108.aeval_smul_of_is_homogeneous hq, h1, mul_zero, mul_zero]
  have h_ne_zero_699 : aeval W.1.rep (X o₁ * q) = 0 :=
    (SmoothHomogeneousPresentation.point_condition_iff_specialises S W W).2 (fun _ _ _ h => h) _ _ ((isHomogeneous_X _ _).mul hq)
      fun p _ => wed_100 p (Set.mem_univ p)
  obtain ⟨a, ha, hwa⟩ := (FieldValuedPoint.base_change_compatible_rep W).exists_nonzero_smul_of_common_image hW
  have hw0 : aeval w (X o₁ * q) = 0 := by
    rw [hwa, intermediate_field_condition_108.aeval_smul_of_is_homogeneous ((isHomogeneous_X _ _).mul hq), h_ne_zero_699, mul_zero]
  rw [map_mul, aeval_X, hwo, one_mul, h_loc_5649 K₀ w hwo] at hw0
  rw [intermediate_field_condition_108.aeval_alg_hom_apply i' w, hw0, map_zero, mul_zero]

theorem homogeneous_presentation_bound (S : SmoothHomogeneousPresentation) (hC : number_field_valuation_hypothesis_2) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.normalized_at o ζ) {ι : Type}
    {ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k} (h_loc_20176 : S.presentation_equations_condition ρ₁) {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅)
    (c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hc : ∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b) (c l) * D (ζ l / ζ b) = 0)
    {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    {x y : Fin (S.r + 1) → L} (hxy : Tangent_1 ρ₁ x y) (hxb : x b = 1) (hyb : y b = 0) :
    ∑ l, aeval x (c l) * y l = 0 := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h_loc_25062 : ∀ i, aeval x (S.ρ i) = 0 := by
    intro i
    obtain ⟨e, he⟩ := S.homogeneous i
    obtain ⟨N, hN⟩ := (h_loc_20176 (S.ρ i) e he).1 (fun P => (FieldValuedPoint.base_change_compatible_rep P).polynomial_window_estimate S.homogeneous i) b
    have := translation_invariant_of_mem_span (fun j => (hxy.2 j).1) hN
    rwa [map_mul, map_pow, aeval_X, hxb, one_pow, one_mul] at this
  have hx : S.ω.projective_chart_condition_1 b x := ⟨hb, hxb, h_loc_25062⟩
  obtain ⟨coordinate_field_variable, hxP⟩ : ∃ P : S.G.FieldValuedPoint L, P.BaseChangeCompatibility x :=
    FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  have h_mem_1387 : ζ b ≠ 0 := by
    intro h_mem_1387
    have h0 := hgen.2.2 L coordinate_field_variable (X b) 1 (isHomogeneous_X _ b) (by simp [h_mem_1387])
    obtain ⟨u, -, hxu⟩ := (FieldValuedPoint.base_change_compatible_rep coordinate_field_variable).exists_nonzero_smul_of_common_image hxP
    have := congrFun hxu b
    rw [aeval_X] at h0
    rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero, hx.2.1] at this
    exact one_ne_zero this
  obtain ⟨K₀, _, _, _, _, Z, -, int_109⟩ := SmoothHomogeneousPresentation.exists_intermediate_field_model hC S hgen
  obtain ⟨o₁, e, he, h_ne_zero_407⟩ : ∃ o₁ e, S.ω.projective_chart_condition_1 o₁ e ∧ (0 : S.G.FieldValuedPoint S.E).BaseChangeCompatibility e :=
    FieldValuedPoint.exists_compatible_coordinates S.homogeneous _
  have h_diff : Z.Specialises_1 S.E (0 : S.G.FieldValuedPoint S.E) := by
    have : (0 : S.G.FieldValuedPoint S.E) ∈ S.binary_witt_polynomials Z := by rw [int_109]; trivial
    exact this
  have h_mem_190 : Z.1.rep o₁ ≠ 0 := h_diff.local_factor_congruence (FieldValuedPoint.base_change_compatible_rep Z) h_ne_zero_407 (by rw [he.2.1]; exact one_ne_zero)
  obtain ⟨w, h_arg_5646⟩ : ∃ w, w = (Z.1.rep o₁)⁻¹ • Z.1.rep := ⟨_, rfl⟩
  have h_loc_4923 : Z.BaseChangeCompatibility w := h_arg_5646 ▸ (FieldValuedPoint.base_change_compatible_rep Z).smul (inv_ne_zero h_mem_190)
  have hwo : w o₁ = 1 := by simp [h_arg_5646, h_mem_190]
  have hwe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w q = 0 → aeval e q = 0 :=
    (FieldValuedPoint.specialises_iff_vanishing h_loc_4923 h_ne_zero_407 hwo he.2.1).1 h_diff
  obtain ⟨M, _, _, _, _, i₀, i₁, hi⟩ := intermediate_field_condition_108.exists_common_field_extension S.k S.E K₀ L
  have hswap : Function.Injective (Algebra.TensorProduct.productMap i₁ i₀) := by
    have e' : Algebra.TensorProduct.productMap i₁ i₀ =
        (Algebra.TensorProduct.productMap i₀ i₁).comp (Algebra.TensorProduct.comm S.E L K₀).toAlgHom :=
      Algebra.TensorProduct.ext' fun a c => by simp [mul_comm]
    rw [e']
    exact hi.comp (Algebra.TensorProduct.comm S.E L K₀).injective
  have hX : (S.G.map S.homogeneous (i₁.restrictScalars S.k) coordinate_field_variable).BaseChangeCompatibility fun m => i₁ (x m) :=
    S.G.base_change_compatibility_map S.homogeneous _ hxP
  have hW : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).BaseChangeCompatibility fun m => i₀ (w m) :=
    S.G.base_change_compatibility_map S.homogeneous _ h_loc_4923
  generalize h_loc_21112 : S.G.map S.homogeneous (i₁.restrictScalars S.k) coordinate_field_variable = base_point_free_map_condition at hX
  generalize h_loc_14994 : S.G.map S.homogeneous (i₀.restrictScalars S.k) Z = block_submodule at hW
  have h_mem_1021 : S.binary_witt_polynomials (base_point_free_map_condition - block_submodule) = Set.univ := by
    obtain ⟨ex, hex⟩ := normalized_valuation_condition_2.exists_specialization_over_base S coordinate_field_variable
    refine Set.eq_univ_of_forall fun p => ?_
    have h1 : Z.Specialises_1 S.E (ex - p) := by
      have : ex - p ∈ S.binary_witt_polynomials Z := by rw [int_109]; trivial
      exact this
    have := HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.field_point_specialization_comparison S.G S.homogeneous i₁ i₀ hswap hex h1
    rw [h_loc_21112, h_loc_14994, sub_sub_cancel] at this
    exact this
  let h_loc_24705 := AlgebraicClosure K
  let h_loc_12919 : S.E →ₐ[S.k] h_loc_24705 := IsAlgClosed.lift
  letI : Algebra S.E h_loc_24705 := h_loc_12919.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E h_loc_24705 := IsScalarTower.of_algebraMap_eq fun c => (h_loc_12919.commutes c).symm
  have h_loc_20620 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap K h_loc_24705 (ζ m)) q = algebraMap K h_loc_24705 (aeval ζ q) := fun q =>
    intermediate_field_condition_108.aeval_alg_hom_apply (IsScalarTower.toAlgHom S.k K h_loc_24705) ζ q
  have h_loc_20118 : S.ω.projective_chart_condition_1 o fun m => algebraMap K h_loc_24705 (ζ m) :=
    ⟨hgen.1.1, show algebraMap K h_loc_24705 (ζ o) = 1 by rw [hgen.1.2.1, map_one], fun i => by rw [h_loc_20620, hgen.1.2.2 i, map_zero]⟩
  obtain ⟨Z₁, h_loc_16244⟩ : ∃ P : S.G.FieldValuedPoint h_loc_24705, P.BaseChangeCompatibility fun m => algebraMap K h_loc_24705 (ζ m) :=
    FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous h_loc_20118.2.2 ⟨o, h_loc_20118.1, by simp [hgen.1.2.1]⟩
  have h_loc_4889 : (base_point_free_map_condition - block_submodule).Specialises_1 S.E Z₁ := normalized_valuation_condition_2.witt_specialization_of_surjective S h_mem_1021 h_loc_24705 Z₁
  have h_loc_9511 : (base_point_free_map_condition - block_submodule).1.rep o ≠ 0 :=
    h_loc_4889.local_factor_congruence (FieldValuedPoint.base_change_compatible_rep _) h_loc_16244 (by simp [hgen.1.2.1])
  obtain ⟨v, h_arg_12360⟩ : ∃ v, v = ((base_point_free_map_condition - block_submodule).1.rep o)⁻¹ • (base_point_free_map_condition - block_submodule).1.rep := ⟨_, rfl⟩
  have h_loc_2056 : (base_point_free_map_condition - block_submodule).BaseChangeCompatibility v := h_arg_12360 ▸ (FieldValuedPoint.base_change_compatible_rep _).smul (inv_ne_zero h_loc_9511)
  have hvo : v o = 1 := by simp [h_arg_12360, h_loc_9511]
  have h2 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval v q = 0 → aeval ζ q = 0 := by
    intro q hq
    have h := (FieldValuedPoint.specialises_iff_vanishing h_loc_2056 h_loc_16244 hvo h_loc_20118.2.1).1 h_loc_4889 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rw [aeval_map_algebraMap, h_loc_20620] at h
    exact (map_eq_zero_iff _ (algebraMap K h_loc_24705).injective).1 h
  have h1 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval ζ q = 0 → aeval v q = 0 := by
    intro q hq
    obtain ⟨q', hq', exi_115⟩ := exists_homogenization_of_total_degree_le q o _ le_rfl
    have h0 : aeval ζ q' = 0 := by rw [exi_115 K ζ hgen.1.2.1, hq]
    have h3 := hgen.2.2 M (base_point_free_map_condition - block_submodule) q' _ hq' h0
    rw [← exi_115 M v hvo, h_arg_12360, intermediate_field_condition_108.aeval_smul_of_is_homogeneous hq', h3, mul_zero]
  obtain ⟨κ, hκ⟩ := exists_alg_hom_of_same_relations_1 ζ hgen.2.1 v h1 h2
  have hvb : v b ≠ 0 := by
    rw [← hκ b]
    exact (map_ne_zero κ).2 h_mem_1387
  have hvc : ∀ m, v m / v b = κ (ζ m / ζ b) := fun m => by rw [map_div₀, hκ, hκ]
  have h_mem_1950 : (0 : S.G.FieldValuedPoint L).BaseChangeCompatibility fun m => algebraMap S.E L (e m) := by
    have := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) h_ne_zero_407
    rw [map_zero] at this
    exact this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete L coordinate_field_variable (0 : S.G.FieldValuedPoint L) x _ hxP h_mem_1950
  have hu : coordinate_field_variable.BaseChangeCompatibility fun m => aeval (Sum.elim x fun m => algebraMap S.E L (e m)) (S.G.law j m) := by
    have h := S.G.sound L coordinate_field_variable (0 : S.G.FieldValuedPoint L) x _ hxP h_mem_1950 j l₀ hjl
    have h' : (coordinate_field_variable - 0).BaseChangeCompatibility _ := h
    rw [sub_zero] at h'
    exact h'
  obtain ⟨u₀, h_mem_1062, h_loc_24253⟩ := hxP.exists_nonzero_smul_of_common_image hu
  let Λ : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m)
  let J : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    ∑ t, C (y t) * aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) (S.G.law j m))
  have h_loc_24996 : ∀ (A : Type) [CommRing A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (fun s => φ (Sum.elim (fun t => C (x t)) X s)) = Sum.elim (fun t => φ (C (x t))) fun s => φ (X s) :=
    fun A _ φ => funext fun s => by cases s <;> rfl
  have hΛ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (Λ m) = aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (S.G.law j m) := by
    intro A _ _ φ hφ m
    rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl, map_polynomial_substitution φ hφ, h_loc_24996]
  have blo_104 : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (J m) = ∑ t, φ (C (y t)) *
          aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (pderiv (Sum.inl t) (S.G.law j m)) := by
    intro A _ _ φ hφ m
    simp only [J, map_sum, map_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_polynomial_substitution φ hφ, h_loc_24996]
  let N := Finset.univ.sup fun l => (c l).totalDegree
  choose ch hch using fun l => exists_homogenization_of_total_degree_le (c l) b N
    (Finset.le_sup (f := fun l => (c l).totalDegree) (Finset.mem_univ l))
  let Q : MvPolynomial (Fin (S.r + 1)) L := ∑ l, aeval Λ (ch l) * (J l * Λ b - Λ l * J b)
  let h_loc_16485 : MvPolynomial (Fin (S.r + 1)) L →+* M := eval₂Hom (i₁ : L →+* M) fun s => i₀ (w s)
  let h_loc_21634 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (e s)
  have h_loc_16960 : ∀ c : S.k, h_loc_16485 (C (algebraMap S.k L c)) = algebraMap S.k M c := fun c => by
    simp [h_loc_16485, IsScalarTower.algebraMap_apply S.k S.E L, IsScalarTower.algebraMap_apply S.k S.E M]
  have h_loc_8339 : ∀ c : S.k, h_loc_21634 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [h_loc_21634]
  have special_linear : ∀ P : MvPolynomial (Fin (S.r + 1)) L, h_loc_16485 P = 0 → h_loc_21634 P = 0 := fun P hP =>
    eval_eq_zero_of_tensor_injective i₁ i₀ hi w e hwe P hP
  have h_le_2620 : (Sum.elim (fun t => h_loc_21634 (C (x t))) fun s => h_loc_21634 (X s)) =
      Sum.elim x fun m => algebraMap S.E L (e m) := by
    funext s
    cases s <;> simp [h_loc_21634]
  have h_loc_8515 : ∀ m, h_loc_21634 (Λ m) = u₀ * x m := by
    intro m
    rw [hΛ L h_loc_21634 h_loc_8339, h_le_2620]
    have := congrFun h_loc_24253 m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact this
  have hcb : h_loc_21634 (Λ b) = u₀ := by rw [h_loc_8515, hx.2.1, mul_one]
  have h_loc_14853 : ∀ m, h_loc_16485 (Λ m) = aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := by
    intro m
    rw [hΛ M h_loc_16485 h_loc_16960]
    have h_loc_19880 : (Sum.elim (fun t => h_loc_16485 (C (x t))) fun s => h_loc_16485 (X s)) =
        Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s) := by
      funext s
      cases s <;> simp [h_loc_16485]
    rw [h_loc_19880]
  have hMb : h_loc_16485 (Λ b) ≠ 0 := fun h0 => h_mem_1062 (hcb ▸ special_linear _ h0)
  have h_ne_zero_1172 : h_loc_16485 (Λ l₀) ≠ 0 := by
    intro h0
    apply hjl
    have := special_linear _ h0
    rw [hΛ L h_loc_21634 h_loc_8339, h_le_2620] at this
    exact this
  have h_loc_304 : (base_point_free_map_condition - block_submodule).BaseChangeCompatibility fun m => h_loc_16485 (Λ m) := by
    have h := S.G.sound M base_point_free_map_condition block_submodule _ _ hX hW j l₀ (by rw [← h_loc_14853]; exact h_ne_zero_1172)
    have e' : (fun m => h_loc_16485 (Λ m)) =
        fun m => aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := funext h_loc_14853
    rw [e']
    exact h
  obtain ⟨u₁, hu₁, h_loc_6472⟩ := h_loc_2056.exists_nonzero_smul_of_common_image h_loc_304
  have h_loc_1570 : ∀ m, h_loc_16485 (Λ m) / h_loc_16485 (Λ b) = κ (ζ m / ζ b) := fun m => by
    rw [← hvc, congrFun h_loc_6472 m, congrFun h_loc_6472 b]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hu₁]
  set U : Fin (S.r + 1) → M := fun m => κ (ζ m / ζ b) with h_arg_1752
  have h_mem_1589 : U b = 1 := by
    show κ (ζ b / ζ b) = 1
    rw [div_self h_mem_1387, map_one]
  have h_loc_5766 : ∀ m, h_loc_16485 (Λ m) = h_loc_16485 (Λ b) * U m := fun m => by
    rw [show U m = κ (ζ m / ζ b) from rfl, ← h_loc_1570 m, mul_div_cancel₀ _ hMb]
  set period_representation_condition_1 : Fin (S.r + 1) → M := fun m => h_loc_16485 (J m) - U m * h_loc_16485 (J b) with h_arg_301
  have h_loc_19936 : period_representation_condition_1 b = 0 := by simp [h_arg_301, h_mem_1589]
  have hξ : IntermediateField.adjoin S.k (Set.range fun m => ζ m / ζ b) = ⊤ := by
    apply top_le_iff.1
    rw [← hgen.2.1]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨m, rfl⟩
    have e1 : ζ m = (ζ m / ζ b) / (ζ o / ζ b) := by rw [hgen.1.2.1]; field_simp
    rw [e1]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)
  have hY : ∀ f : MvPolynomial (Fin (S.r + 1)) S.k, aeval (fun m => ζ m / ζ b) f = 0 →
      ∑ l, aeval U (pderiv l f) * period_representation_condition_1 l = 0 := by
    intro f hf
    obtain ⟨exists_support_pairing, hfh, hfe⟩ := exists_homogenization_of_total_degree_le f b f.totalDegree le_rfl
    have h_loc_7946 : ζ = ζ b • fun m => ζ m / ζ b := funext fun m => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_div_cancel₀ _ h_mem_1387]
    have h_loc_24333 : aeval ζ exists_support_pairing = 0 := by
      rw [h_loc_7946, intermediate_field_condition_108.aeval_smul_of_is_homogeneous hfh, hfe K (fun m => ζ m / ζ b) (div_self h_mem_1387), hf,
        mul_zero]
    have h_loc_7569 : ∀ (F : Type) [Field F] [Algebra S.k F] (P : S.G.FieldValuedPoint F) (z : Fin (S.r + 1) → F), P.BaseChangeCompatibility z →
        aeval z exists_support_pairing = 0 := by
      intro F _ _ P z hz
      have h0 := hgen.2.2 F P exists_support_pairing _ hfh h_loc_24333
      obtain ⟨a, -, hza⟩ := (FieldValuedPoint.base_change_compatible_rep P).exists_nonzero_smul_of_common_image hz
      rw [hza, intermediate_field_condition_108.aeval_smul_of_is_homogeneous hfh, h0, mul_zero]
    have hcc : constantCoeff exists_support_pairing = 0 := by
      have h0 : aeval ((0 : K) • ζ) exists_support_pairing = 0 := by
        rw [intermediate_field_condition_108.aeval_smul_of_is_homogeneous hfh, h_loc_24333, mul_zero]
      rw [zero_smul, aeval_zero] at h0
      exact (map_eq_zero_iff _ (algebraMap S.k K).injective).1 h0
    have eq_zero_of_rat_mul_integral : ∀ (F : Type) [Field F] [Algebra S.k F], aeval (0 : Fin (S.r + 1) → F) exists_support_pairing = 0 := fun F _ _ => by
      rw [aeval_zero, hcc, map_zero]
    let G : MvPolynomial (Fin (S.r + 1)) L := ∑ m, aeval Λ (pderiv m exists_support_pairing) * J m
    have h_loc_12116 : ∀ (P' : S.G.FieldValuedPoint S.E) (z' : Fin (S.r + 1) → S.E), P'.BaseChangeCompatibility z' → z' o₁ = 1 →
        eval₂ (RingHom.id L) (fun s => algebraMap S.E L (z' s)) G = 0 := by
      intro P' z' hP' _
      let h_loc_4659 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (z' s)
      have h_loc_21117 : ∀ c : S.k, h_loc_4659 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [h_loc_4659]
      have h_loc_20238 : (Sum.elim (fun t => h_loc_4659 (C (x t))) fun s => h_loc_4659 (X s)) =
          Sum.elim x fun s => algebraMap S.E L (z' s) := by
        funext s
        cases s <;> simp [h_loc_4659]
      let h_loc_18367 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun m =>
        aeval (Sum.elim X fun s => C (z' s)) (S.G.law j m)
      have h_loc_4150 : ∀ (P : S.G.FieldValuedPoint S.E) (z : Fin (S.r + 1) → S.E), P.BaseChangeCompatibility z → z b = 1 → aeval z (aeval h_loc_18367 exists_support_pairing) = 0 := by
        intro P z hP _
        have hc' := intermediate_field_condition_108.aeval_alg_hom_apply ((aeval z).restrictScalars S.k) h_loc_18367 exists_support_pairing
        simp only [AlgHom.restrictScalars_apply] at hc'
        rw [← hc']
        have h_loc_7099 : ∀ m, aeval z (h_loc_18367 m) = aeval (Sum.elim z z') (S.G.law j m) := fun m => by
          simp only [h_loc_18367, aeval_sum_elim_constants z z', Algebra.algebraMap_self_apply]
        simp only [h_loc_7099]
        by_cases eva_108 : ∃ m, aeval (Sum.elim z z') (S.G.law j m) ≠ 0
        · obtain ⟨m, hm⟩ := eva_108
          exact h_loc_7569 S.E (P - P') _ (S.G.sound S.E P P' z z' hP hP' j m hm)
        · push_neg at eva_108
          rw [show (fun m => aeval (Sum.elim z z') (S.G.law j m)) = 0 from funext eva_108]
          exact eq_zero_of_rat_mul_integral S.E
      have hD := tangent_vector_relation S h_loc_20176 hxy hxb hyb _ h_loc_4150
      rw [polynomial_substitution_chain_rule exists_support_pairing h_loc_18367 x y] at hD
      refine Eq.trans ?_ hD
      show h_loc_4659 G = _
      simp only [G, map_sum, map_mul, map_polynomial_substitution h_loc_4659 h_loc_21117, hΛ L h_loc_4659 h_loc_21117, blo_104 L h_loc_4659 h_loc_21117, h_loc_20238]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      · simp only [h_loc_18367, aeval_sum_elim_constants]
      · refine Finset.sum_congr rfl fun t _ => ?_
        simp only [h_loc_18367, partial_specialize_right, aeval_sum_elim_constants]
        rw [mul_comm]
        simp [h_loc_4659]
    have h_loc_3028 : h_loc_16485 G = 0 := point_coordinates_common_extension S i₁ i₀ h_loc_4923 hwo G h_loc_12116
    simp only [G, map_sum, map_mul, map_polynomial_substitution h_loc_16485 h_loc_16960] at h_loc_3028
    have hpd : ∀ m, aeval (fun i => h_loc_16485 (Λ i)) (pderiv m exists_support_pairing) =
        h_loc_16485 (Λ b) ^ (f.totalDegree - 1) * aeval U (pderiv m exists_support_pairing) := fun m => by
      rw [show (fun i => h_loc_16485 (Λ i)) = h_loc_16485 (Λ b) • U from funext fun i => by rw [h_loc_5766]; rfl,
        intermediate_field_condition_108.aeval_smul_of_is_homogeneous (hfh.pderiv (i := m))]
    simp only [hpd, mul_assoc] at h_loc_3028
    rw [← Finset.mul_sum] at h_loc_3028
    have hG' : ∑ m, aeval U (pderiv m exists_support_pairing) * h_loc_16485 (J m) = 0 :=
      (mul_eq_zero.1 h_loc_3028).resolve_left (pow_ne_zero _ hMb)
    have hfU : aeval U f = 0 := by
      rw [h_arg_1752, intermediate_field_condition_108.aeval_alg_hom_apply κ (fun m => ζ m / ζ b) f, hf, map_zero]
    have h_loc_22855 : ∑ m, U m * aeval U (pderiv m exists_support_pairing) = 0 := by
      have := congrArg (aeval U) hfh.sum_X_mul_pderiv
      simp only [map_sum, map_mul, aeval_X, map_nsmul] at this
      rw [this, hfe M U h_mem_1589, hfU, smul_zero]
    rw [tangent_eval_eq_of_eq_on_hyperplane f exists_support_pairing b (fun A _ _ z hz => (hfe A z hz).symm) U period_representation_condition_1 h_mem_1589 h_loc_19936]
    simp only [h_arg_301, mul_sub, Finset.sum_sub_distrib]
    rw [hG']
    have spe_100 : ∑ m, aeval U (pderiv m exists_support_pairing) * (U m * h_loc_16485 (J b)) = h_loc_16485 (J b) * ∑ m, U m * aeval U (pderiv m exists_support_pairing) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [spe_100, h_loc_22855, mul_zero, sub_zero]
  have h_le_1633 : h_loc_16485 Q = 0 := by
    have h_loc_16414 := adjoin_generators_coordinate_condition hξ κ c hc period_representation_condition_1 hY
    simp only [Q, map_sum, map_mul, map_sub, map_polynomial_substitution h_loc_16485 h_loc_16960]
    have e1 : ∀ l, aeval (fun m => h_loc_16485 (Λ m)) (ch l) = h_loc_16485 (Λ b) ^ N * aeval U (c l) := fun l => by
      rw [show (fun m => h_loc_16485 (Λ m)) = h_loc_16485 (Λ b) • U from funext fun m => by rw [h_loc_5766]; rfl,
        intermediate_field_condition_108.aeval_smul_of_is_homogeneous (hch l).1, (hch l).2 M U h_mem_1589]
    simp only [e1]
    rw [show (∑ l, h_loc_16485 (Λ b) ^ N * aeval U (c l) * (h_loc_16485 (J l) * h_loc_16485 (Λ b) - h_loc_16485 (Λ l) * h_loc_16485 (J b))) =
        h_loc_16485 (Λ b) ^ (N + 1) * ∑ l, aeval U (c l) * period_representation_condition_1 l by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_loc_5766 l]
      simp only [h_arg_301]
      ring, h_loc_16414, mul_zero]
  have stable_subspace_of_commuting_span : ∀ m, h_loc_21634 (J m) - x m * h_loc_21634 (J b) = u₀ * y m := by
    intro m
    let A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
      aeval (Sum.elim X fun s => C (e s)) (S.G.law j l)
    have wed_100 : ∀ (P : S.G.FieldValuedPoint S.E) (z : Fin (S.r + 1) → S.E), P.BaseChangeCompatibility z → z b = 1 →
        aeval z (A m * X b - A b * X m) = 0 := by
      intro P z hP _
      have h_loc_7099 : ∀ l, aeval z (A l) = aeval (Sum.elim z e) (S.G.law j l) := fun l => by
        simp only [A, aeval_sum_elim_constants z e, Algebra.algebraMap_self_apply]
      simp only [map_sub, map_mul, aeval_X, h_loc_7099]
      by_cases eva_108 : ∃ l, aeval (Sum.elim z e) (S.G.law j l) ≠ 0
      · obtain ⟨l, hl⟩ := eva_108
        have h := S.G.sound S.E P (0 : S.G.FieldValuedPoint S.E) z e hP h_ne_zero_407 j l hl
        have h' : (P - 0).BaseChangeCompatibility _ := h
        rw [sub_zero] at h'
        obtain ⟨a, -, hza⟩ := hP.exists_nonzero_smul_of_common_image h'
        have h_le_1494 := congrFun hza m
        have hzb := congrFun hza b
        simp only [Pi.smul_apply, smul_eq_mul] at h_le_1494 hzb
        rw [h_le_1494, hzb]
        ring
      · push_neg at eva_108
        rw [eva_108 m, eva_108 b]
        ring
    have hD := tangent_vector_relation S h_loc_20176 hxy hxb hyb _ wed_100
    have hDA : ∀ l, ∑ t, aeval x (pderiv t (A l)) * y t = h_loc_21634 (J l) := by
      intro l
      rw [blo_104 L h_loc_21634 h_loc_8339, h_le_2620]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [A, partial_specialize_right, aeval_sum_elim_constants]
      rw [mul_comm]
      simp [h_loc_21634]
    have hAx : ∀ l, aeval x (A l) = u₀ * x l := fun l => by
      have hl := congrFun h_loc_24253 l
      simp only [Pi.smul_apply, smul_eq_mul] at hl
      simp only [A, aeval_sum_elim_constants]
      exact hl
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, directional_derivative_mul_variable, hDA, hAx, hxb, hyb] at hD
    linear_combination hD
  have h_loc_23428 := special_linear Q h_le_1633
  simp only [Q, map_sum, map_mul, map_sub, map_polynomial_substitution h_loc_21634 h_loc_8339, h_loc_8515] at h_loc_23428
  have e2 : ∀ l, aeval (fun t => u₀ * x t) (ch l) = u₀ ^ N * aeval x (c l) := fun l => by
    rw [show (fun t => u₀ * x t) = u₀ • x from rfl, intermediate_field_condition_108.aeval_smul_of_is_homogeneous (hch l).1,
      (hch l).2 L x hxb]
  simp only [e2, hxb, mul_one] at h_loc_23428
  rw [show (∑ l, u₀ ^ N * aeval x (c l) * (h_loc_21634 (J l) * u₀ - u₀ * x l * h_loc_21634 (J b))) =
      u₀ ^ (N + 2) * ∑ l, aeval x (c l) * y l by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := stable_subspace_of_commuting_span l
    linear_combination (u₀ ^ (N + 1) * aeval x (c l)) * this] at h_loc_23428
  exact (mul_eq_zero.1 h_loc_23428).resolve_left (pow_ne_zero _ h_mem_1062)

end Corollaries_1.LogCotangent_1.intermediate_degree_of_valuation_and_extension
