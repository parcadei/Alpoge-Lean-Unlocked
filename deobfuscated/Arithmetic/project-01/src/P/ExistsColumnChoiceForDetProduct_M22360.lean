import P.Eval2SmulOfIsHomogeneous_M13484
import P.ExistsAdjoinLift_M35801

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1.HomogeneousValuations

section
variable {N n a b e d r : ℕ} {A K J Ω : Type} [CommRing A] [Field K] {γ : map_111 N n a A}

theorem exists_column_choice_for_det_product {I : Ideal (is_polynomial_map N A)} (can : ExponentialIntegrabilityBounds n a b e I γ) {φ : A →+* K} {p : Fin N → K} (on : power_series_evaluation_condition I φ p) {w : Fin (n + 1) → Fin N → K}
    (hw : ∀ i, w i ∈ tangent_1 I φ p) : ∃ m : K, ∀ l S, m * eval₂ φ p (γ l S) = p l ^ e * ∏ t, (Matrix.of fun i j => w i (S t j)).det := by
  obtain ⟨v, c, -, sp, c0, h⟩ := can.2 K φ p on.1 on.2
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun K).1
    (show w i ∈ Submodule.span K (Set.range v) by rw [← SetLike.mem_coe, sp]; exact hw i)
  refine ⟨(Matrix.of M).det ^ a / c, fun l S => ?_⟩
  have q : ∀ t, (Matrix.of fun i j => w i (S t j)).det = (Matrix.of M).det * (Matrix.of fun i j => v i (S t j)).det := fun t => by
    rw [← Matrix.det_mul]
    congr 1
    ext i j
    simp [Matrix.mul_apply, ← hM i, Finset.sum_apply]
  rw [h, Finset.prod_congr rfl fun t _ => q t, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  field_simp

variable [Fintype J] {G : J → is_polynomial_map N A}

theorem homogeneous_system_nonvanishing (o : ReductionAndAtlasHypotheses) (can : ExponentialIntegrabilityBounds n a b e (gen G) γ) (l : Fin N) : ∃ (u : ℕ) (q : J ⊕ Fin N × (Fin a → Fin (n + 1) → Fin N) → is_polynomial_map N A),
    ∑ s, q s * Sum.elim G (fun s => γ s.1 s.2) s = (X l * 1) ^ u := by
  have : ∀ (K : Type) [Field K] (φ : A →+* K) x, power_series_evaluation_condition (gen (Sum.elim G fun s : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ s.1 s.2)) φ x →
      eval₂ φ x (1 : is_polynomial_map N A) = 0 := fun K _ φ x on => by
    have z := (((o.gen N A _ _).1 K φ x).1.1 on).2
    obtain ⟨v, c, li, -, c0, h⟩ := can.2 K φ x on.1 (((o.gen N A J G).1 K φ x).1.2 ⟨on.1, fun j => z (.inl j)⟩).2
    exact absurd ((o.matrix_linear_independence_4 N n a e A K γ φ x v).2.1 on.1 li c 0 h fun l S => (z (.inr (l, S))).trans (by ring)) c0
  obtain ⟨u, h⟩ := (o.sat N A _).2.2.2.2.1 1 this l
  exact ⟨u, Ideal.mem_span_range_iff_exists_fun.1 h⟩

theorem mem_tangent_base_change_iff (o : ReductionAndAtlasHypotheses) {B : Type} [CommRing B] (ι : A →+* B) (φ : B →+* K) (p w : Fin N → K) (h : w ∈ tangent_1 (gen (eval_eq_zero_of_aeval_eq_zero_of_indep ι G)) φ p) :
    w ∈ tangent_1 (gen G) (φ.comp ι) p := fun f hf => by
  have := h (map ι f) (by rw [((o.gen N A J G).2.2.2 B ι).1]; exact Ideal.mem_map_of_mem _ hf)
  simpa only [pderiv_map, eval₂_map] using this

theorem exists_quartic_duplication_matrix (o : ReductionAndAtlasHypotheses) (ha : 0 < a) (hG : ∀ q, (G q).IsHomogeneous d) (can : ExponentialIntegrabilityBounds n a b e (gen G) γ) (j : A →+* K) (z : Fin r → Fin N → K)
    (υ : K) (l l' : Fin r → Fin N) (S : Fin r → Fin n → Fin N) (on : ∀ i q, eval₂ j (z i) (G q) = 0)
    (int : ∀ O : ValuationSubring K, (∀ c, j c ∈ O) → (∀ i, z i (l' i) ≠ 0 ∧ ∀ q, z i q / z i (l' i) ∈ O) →
      υ ^ a * ∏ i, eval₂ j (z i) (recursive_weight_bound γ (l i) (S i)) / z i (l' i) ^ b ∈ O) {R : Ω → ℝ} {hR : ∀ ω, 1 ≤ R ω} (φ : Ω → A →+* ℂ)
    (hφ : ∀ c, (fun ω => φ ω c) ∈ exists_simple_lie_algebra_realization R hR) (p : Ω → Fin r → Fin N → ℂ) (u : Ω → ℂ) (w : Ω → Fin r → Fin (n + 1) → Fin N → ℂ)
    (T : Ω → Subring (K × ℂ)) (hT : ∀ ω, PlaceSpecialization (T ω)) (relation_witness_compatible : ∀ ω c, (j c, φ ω c) ∈ T ω) (LocalConjugateCompatibility : ∀ ω i q, (z i q, p ω i q) ∈ T ω)
    (coordinate_comparison : ∀ ω, (υ, u ω) ∈ T ω) (p1 : ∀ ω i, p ω i (l i) = 1) (homogeneous_relation_matrix : ∀ ω i q, ‖p ω i q‖ ≤ ‖p ω i (l' i)‖)
    (tg : ∀ ω i s, w ω i s ∈ tangent_1 (gen G) (φ ω) (p ω i))
    (norm_sq_mul_pow_le_sum_of_squares : ∀ ω i (S : Fin (n + 1) → Fin N), ‖(Matrix.of fun s t => w ω i s (S t)).det‖ ≤ ‖p ω i‖ ^ (n + 1)) :
    (fun ω => u ω * ∏ i, (Matrix.of fun s t => w ω i s ((Fin.cons (l i) (S i) : Fin (n + 1) → _) t)).det) ∈ exists_simple_lie_algebra_realization R hR := by
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨h_loc_16306⟩⟩
  · exact mem_realization_of_norm_le_one fun ω => isEmptyElim ω
  have t0 : ∀ ω i, p ω i (l' i) ≠ 0 := fun ω i => norm_pos_iff.1 (one_pos.trans_le (by simpa only [p1, norm_one] using homogeneous_relation_matrix ω i (l i)))
  have symmetric_shear_conjugation : ∀ ω i q, eval₂ (φ ω) (p ω i) (G q) = 0 := fun ω i q => (hT ω).zero _ (by rw [← on i q]; exact eval_mem_weight_filtration (T ω) (relation_witness_compatible ω) (LocalConjugateCompatibility ω i) (G q))
  choose m hm using fun ω i => exists_column_choice_for_det_product can (((o.gen N A J G).1 ℂ (φ ω) (p ω i)).1.2 ⟨fun h => t0 ω i (congrFun h _), symmetric_shear_conjugation ω i⟩) (tg ω i)
  have evr_100 : ∀ i q, (fun ω => p ω i q / p ω i (l' i)) ∈ exists_simple_lie_algebra_realization R hR := fun i q => mem_realization_of_norm_le_one fun ω => by
    rw [norm_div]
    exact div_le_one_of_le₀ (homogeneous_relation_matrix ω i q) (norm_nonneg _)
  have h1 : (fun ω => u ω ^ a * ∏ i, eval₂ (φ ω) (p ω i) (recursive_weight_bound γ (l i) (S i)) / p ω i (l' i) ^ b) ∈ exists_simple_lie_algebra_realization R hR :=
    mem_realization_of_local_condition T hT (υ ^ a * ∏ i, eval₂ j (z i) (recursive_weight_bound γ (l i) (S i)) / z i (l' i) ^ b)
      (fun ω => (T ω).mul_mem ((T ω).pow_mem (coordinate_comparison ω) a) (prod_mem_place_relation _ fun i => (hT ω).hol_100 (eval_mem_weight_filtration _ (relation_witness_compatible ω) (LocalConjugateCompatibility ω i) _)
        (show (z i (l' i) ^ b, p ω i (l' i) ^ b) ∈ T ω from (T ω).pow_mem (LocalConjugateCompatibility ω i (l' i)) b) (pow_ne_zero _ (t0 ω i))))
      fun O h => int O (fun c => h _ _ (hφ c) fun ω => relation_witness_compatible ω c) fun i =>
        ⟨(hT h_loc_16306).eval_ne_zero_iff_eventually (LocalConjugateCompatibility h_loc_16306 i _) (t0 h_loc_16306 i), fun q => h _ _ (evr_100 i q) fun ω => (hT ω).hol_100 (LocalConjugateCompatibility ω i q) (LocalConjugateCompatibility ω i _) (t0 ω i)⟩
  have h2 : ∀ i, (fun ω => m ω i * p ω i (l' i) ^ b) ∈ exists_simple_lie_algebra_realization R hR := fun i => by
    obtain ⟨c, q, hq⟩ := homogeneous_system_nonvanishing o can (l' i)
    have : ∑ s, ((fun ω => eval₂ (φ ω) ((p ω i (l' i))⁻¹ • p ω i) (q s)) * fun ω => m ω i * p ω i (l' i) ^ b *
        eval₂ (φ ω) ((p ω i (l' i))⁻¹ • p ω i) (Sum.elim G (fun s => γ s.1 s.2) s)) ∈ exists_simple_lie_algebra_realization R hR := by
      refine sum_mem fun s _ => mul_mem (eval_family_mem_realization hφ (fun q => by simpa only [div_eq_inv_mul, Pi.smul_apply, smul_eq_mul] using evr_100 i q) _) (mem_realization_of_norm_le_one fun ω => ?_)
      rcases s with s | ⟨l₁, S₁⟩
      · rw [Sum.elim_inl, eval2_smul_of_is_homogeneous (hG s), symmetric_shear_conjugation]
        simp
      have v : m ω i * p ω i (l' i) ^ b * ((p ω i (l' i))⁻¹ ^ (e + a * (n + 1) + b) * eval₂ (φ ω) (p ω i) (γ l₁ S₁)) =
          m ω i * eval₂ (φ ω) (p ω i) (γ l₁ S₁) / p ω i (l' i) ^ (e + a * (n + 1)) := by
        have := t0 ω i
        rw [pow_add _ _ b, inv_pow, inv_pow]
        field_simp
      rw [Sum.elim_inr, eval2_smul_of_is_homogeneous (can.1 l₁ S₁), v, hm, norm_div, norm_mul, norm_pow, norm_pow, norm_prod, pow_add]
      refine div_le_one_of_le₀ (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (homogeneous_relation_matrix ω i l₁) _) ?_ (by positivity) (by positivity)) (by positivity)
      calc _ ≤ ∏ _t : Fin a, ‖p ω i (l' i)‖ ^ (n + 1) := by
            gcongr with t
            exact (norm_sq_mul_pow_le_sum_of_squares ω i _).trans (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (homogeneous_relation_matrix ω i)) _)
        _ = _ := by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
    convert this using 1
    funext ω
    have v := congrArg (eval₂ (φ ω) ((p ω i (l' i))⁻¹ • p ω i)) hq
    rw [eval₂_sum, eval₂_pow, mul_one, eval₂_X, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ (t0 ω i), one_pow] at v
    rw [Finset.sum_apply]
    refine (mul_one _).symm.trans ?_
    rw [← v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Pi.mul_apply, eval₂_mul]; ring
  refine mem_of_pow_mem_3 ha ?_
  convert mul_mem h1 (prod_mem fun i (_ : i ∈ Finset.univ) => h2 i) using 1
  funext ω
  rw [Pi.mul_apply, Finset.prod_apply, mul_pow, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have v := hm ω i (l i) fun _ => Fin.cons (l i) (S i)
  rw [p1, one_pow, one_mul, Finset.prod_const, Finset.card_fin] at v
  have := t0 ω i
  rw [← v, recursive_weight_bound]
  field_simp

end

section
variable (k : Type) {A J J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {σ : ValuativeRankOneBounds} {m : ℕ}
  (y : Fin m → A) (G : J → is_polynomial_map σ.N A) (G' : J' → is_polynomial_map σ.N' A) (P : CompatibleCoordinateModel σ A)

structure LocalMatrixApproximation (β : Fin σ.q) (l' : Fin σ.r → Fin σ.N) where
  φ : A →ₐ[k] ℂ
  R : ℝ
  x : Fin σ.N' → ℂ
  w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ
  h1 : 1 ≤ R
  h2 : ∀ i, ‖φ (y i)‖ ≤ R
  h3 : power_series_evaluation_condition (gen G') (φ : A →+* ℂ) x
  h4 : eval₂ (φ : A →+* ℂ) x (P.h β) ≠ 0
  h5 : ∀ i, (∀ a, w i a ∈ tangent_1 (gen G) (φ : A →+* ℂ) (P.field_range_le_of_ratios_generate (φ : A →+* ℂ) β x i)) ∧ ∀ S : Fin (σ.n + 1) → Fin σ.N,
    ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖P.field_range_le_of_ratios_generate (φ : A →+* ℂ) β x i‖ ^ (σ.n + 1)
  abv_100 : ∀ i q, ‖P.field_range_le_of_ratios_generate (φ : A →+* ℂ) β x i q‖ ≤ ‖P.field_range_le_of_ratios_generate (φ : A →+* ℂ) β x i (l' i)‖

theorem coordinate_minor_mem_valuation_ring (h : ∀ β l', (fun s : LocalMatrixApproximation k y G G' P β l' => eval₂ (s.φ : A →+* ℂ) s.x (P.u β) / eval₂ (s.φ : A →+* ℂ) s.x (P.h β) *
    ∏ i, (Matrix.of fun a b => s.w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det) ∈ exists_simple_lie_algebra_realization (·.R) (·.h1)) : coordinate_model_compatibility k y G G' P := by
  choose B c p h using h
  refine ⟨∑ s : Fin σ.q × (Fin σ.r → Fin σ.N), B s.1 s.2, ∑ s : Fin σ.q × (Fin σ.r → Fin σ.N), c s.1 s.2, fun φ R h1 h2 x h3 β h4 w h5 => ?_⟩
  choose l' hl using fun i => (haveI : Nonempty (Fin σ.N) := ⟨σ.l β i⟩; Finite.exists_max fun q => ‖P.field_range_le_of_ratios_generate (φ : A →+* ℂ) β x i q‖)
  exact (h β l' ⟨φ, R, x, w, h1, h2, h3, h4, h5, hl⟩).trans (mul_le_mul
    (Finset.single_le_sum (f := fun s : Fin σ.q × (Fin σ.r → Fin σ.N) => B s.1 s.2) (fun s _ => p _ _) (Finset.mem_univ (β, l')))
    (pow_le_pow_right₀ h1 (Finset.single_le_sum (f := fun s : Fin σ.q × (Fin σ.r → Fin σ.N) => c s.1 s.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (β, l'))))
    (pow_nonneg (zero_le_one.trans h1) _) (Finset.sum_nonneg fun s _ => p _ _))

end

theorem scalar_tower_domain_extension (o : ReductionAndAtlasHypotheses) (exists_computable_phase_bound : witt_growth_condition) {σ : ValuativeRankOneBounds} {k E L A J J' : Type} [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L]
    [Algebra E L] [IsScalarTower k E L] [CommRing A] [IsDomain A] [Algebra k A] [Fintype J] [Fintype J'] {a b c d e m κ p : ℕ} {τ : Fin p → E} {y : Fin m → E}
    {A₀ : Subalgebra k E} {G : J → is_polynomial_map σ.N A₀} {γ : map_111 σ.N σ.n a E} {γ₀ : map_111 σ.N σ.n a A₀} {l₀ : Fin σ.N} {S₀ : Fin σ.n → Fin σ.N}
    {x : Fin σ.r → Fin σ.N → L} {D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L} {ω : L} {z : Fin σ.N' → L} {v : A →+* E} {G' : J' → is_polynomial_map σ.N' A}
    {P : CompatibleCoordinateModel σ A} {y₁ : Fin m → A} {ι : A₀ →+* A} (ha : 0 < a) (g : A₀ = Algebra.adjoin k (Set.range y))
    (hγ : ∀ l S, map (A₀.val : A₀ →+* E) (γ₀ l S) = γ l S) (hom : ∀ s, (G s).IsHomogeneous d) (can : ExponentialIntegrabilityBounds σ.n a b e (gen G) γ₀)
    (local_exponent_sum_sub_correction : FilteredPolynomialPointData b κ τ y (eval_eq_zero_of_aeval_eq_zero_of_indep (A₀.val : A₀ →+* E) G) γ l₀ S₀ x D ω) (pa : FilteredCoordinateParameters b (eval_eq_zero_of_aeval_eq_zero_of_indep v G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep v) γ l₀ S₀ x D ω z)
    (inj : Function.Injective v) (cont_diff_at_smul_fderiv_apply : polynomial_map_family_bound c G') (cp : v.comp ι = A₀.val) (hF : ∀ c, ∃ F : MvPolynomial (Fin m) k, ι c = aeval y₁ F) :
    coordinate_model_compatibility k y₁ (eval_eq_zero_of_aeval_eq_zero_of_indep ι G) G' P := by
  refine coordinate_minor_mem_valuation_ring k y₁ _ G' P fun β l' => ?_
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := homogeneous_chart_coordinates pa inj β
  have H := fun s : LocalMatrixApproximation k y₁ (eval_eq_zero_of_aeval_eq_zero_of_indep ι G) G' P β l' => homogeneous_polynomial_map_transform pa exists_computable_phase_bound inj cont_diff_at_smul_fderiv_apply _ _ s.h3
  refine exists_quartic_duplication_matrix (Ω := LocalMatrixApproximation k y₁ (eval_eq_zero_of_aeval_eq_zero_of_indep ι G) G' P β l') o ha hom can ((algebraMap E L).comp (A₀.val : A₀ →+* E)) (fun i => (x i (σ.l β i))⁻¹ • x i)
    (eval₂ ((algebraMap E L).comp v) z (P.u β) / eval₂ ((algebraMap E L).comp v) z (P.h β)) (σ.l β) l' (σ.S β) (fun i s => ?_) (fun O hc hx => ?_)
    (fun s => (s.φ : A →+* ℂ).comp ι) (fun c => ?_) (fun s => P.field_range_le_of_ratios_generate (s.φ : A →+* ℂ) β s.x)
    (fun s => eval₂ (s.φ : A →+* ℂ) s.x (P.u β) / eval₂ (s.φ : A →+* ℂ) s.x (P.h β)) (fun s => s.w)
    (fun s => exists_valuation_extension_adjoin ((algebraMap E L).comp v) (s.φ : A →+* ℂ) z s.x) (fun s => adjoin_place_specialization (H s)) (fun s c => ?_) (fun s i t => ?_)
    (fun s => eval_ratio_mem_extension (H s) dot_product_singleton_words m1 s.h4) (fun s i => ?_) (fun s => s.abv_100) (fun s i t => mem_tangent_base_change_iff o ι _ _ _ ((s.h5 i).1 t)) fun s i => (s.h5 i).2
  · rw [eval2_smul_of_is_homogeneous (hom s), ← eval₂_map]
    exact mul_eq_zero_of_right _ ((local_exponent_sum_sub_correction.on i).1.2 _ (Ideal.subset_span ⟨s, rfl⟩))
  · rw [normalized_chart_evaluation_ratio pa hγ β l' fun i => (hx i).1]
    exact polynomial_product_degree_filtration local_exponent_sum_sub_correction g _ l' O hc hx
  · obtain ⟨F, hF⟩ := hF c
    refine weighted_norm_bound_transfer (eval_family_mem_realization (φ := fun _ => algebraMap k ℂ) (fun c => const_mem_analytic_space _) (fun i => mem_realization_of_norm_le fun s : LocalMatrixApproximation k y₁ (eval_eq_zero_of_aeval_eq_zero_of_indep ι G) G' P β l' => s.h2 i) F) fun s => le_of_eq ?_
    rw [RingHom.comp_apply, hF, ← aeval_def, ← comp_aeval_apply]
    rfl
  · rw [← cp]
    exact base_pair_mem_adjoin (ι c)
  · rw [chart_coordinate_evaluation_ratio pa]
    exact eval_ratio_mem_extension (H s) ((ad_cube_apply_eq_ad_apply i).2 t) m1 s.h4
  · rw [CompatibleCoordinateModel.field_range_le_of_ratios_generate, (ad_cube_apply_eq_ad_apply i).1]
    exact div_self s.h4

end ProjectiveVarieties_1.HomogeneousValuations

namespace ProjectiveVarieties_1
open HomogeneousValuations

theorem valuation_bound_of_witt_growth : ReductionAndAtlasHypotheses → witt_growth_condition → coordinate_model_compatibility_criterion := by
  intro o exists_computable_phase_bound k E L J _ _ _ _ _ _ _ _ _ N n d a b e r m p κ τ δ y A₀ G G₀ γ γ₀ l₀ S₀ x D ω ha _ weierstrass_invariants_and_torsion_mem hG hγ hom can local_exponent_sum_sub_correction N' d' q e' q' l S G' P z pa
  obtain ⟨T, fin, hT⟩ := o.finite_field_of_ideal_conditions N' (r * n) d' 0 0 E (Fin q') G' pa.pro_100
  refine ⟨T, fin, fun A τ₁ y₁ G₁ group_eq P₁ _ root_coroot_compatibility_3 _ hy e1 e2 spe_100 => ?_⟩
  have inj : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have inj₀ : Function.Injective (A₀.val : A₀ →+* E) := Subtype.val_injective
  have cont_diff_at_smul_fderiv_apply := (hT A A.val group_eq inj (fun t h => ⟨⟨t, root_coroot_compatibility_3 h⟩, rfl⟩) e2).2.1
  obtain ⟨ι, cp, hF⟩ := exists_adjoin_lift weierstrass_invariants_and_torsion_mem.gen hy
  have finite_prime_condition_of_max_valuation_diff : eval_eq_zero_of_aeval_eq_zero_of_indep ι G₀ = G₁ := funext fun s => map_injective _ inj (by rw [eval_eq_zero_of_aeval_eq_zero_of_indep, map_map, cp]; exact (congrFun hG s).trans (congrFun e1 s).symm)
  subst e2 spe_100 hG finite_prime_condition_of_max_valuation_diff
  exact scalar_tower_domain_extension (σ := ⟨N, n, d, N', d', r, q, e', l, S⟩) o exists_computable_phase_bound ha weierstrass_invariants_and_torsion_mem.gen hγ (fun s => IsHomogeneous.of_map inj₀ (hom s)) can local_exponent_sum_sub_correction pa inj cont_diff_at_smul_fderiv_apply cp hF

end ProjectiveVarieties_1
