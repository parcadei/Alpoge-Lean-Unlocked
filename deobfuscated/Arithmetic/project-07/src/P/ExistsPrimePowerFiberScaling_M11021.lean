module
public import P.ExistsAlgClosedValuationExtension_M83298

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime.SiegelGeneratorStep
open Module AbcStatement_1 Filter Matrix w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion

def derivation_matrix {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K) (f : Fin r → K) :
    Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (f k) / f k

theorem det_map_derivation_matrix_ne_zero {K K' : Type} [Field K] [CharZero K] [Field K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (h : der_108 v f ≠ 0) : ((derivation_matrix v f).map j).det ≠ 0 := by
  have e : ((derivation_matrix v f).map j).det = j (derivation_matrix v f).det := (RingHom.map_det j _).symm
  rw [e]
  exact (map_ne_zero j).2 h

theorem derivation_embedding_linear_combination {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (u : Derivation ℚ K' K') (c : Fin r → K')
    (hu : ∀ x, u (j x) = ∑ a, c a * j (v a x)) (f : Fin r → K) (k : Fin r) :
    u (j (f k)) / j (f k) = (c ᵥ* (derivation_matrix v f).map j) k := by
  simp only [hu, vecMul, dotProduct, Matrix.map_apply, derivation_matrix, Matrix.of_apply, map_div₀, Finset.sum_div,
    mul_div_assoc]

theorem derivation_combination_map {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (u : Derivation ℚ K' K') (c : Fin r → K')
    (hu : ∀ x, u (j x) = ∑ a, c a * j (v a x)) (f : Fin r → K) (h : Fin r → K') :
    reflected_polynomial_derivation_bound (fun k => j (f k)) h u = c ⬝ᵥ ((derivation_matrix v f).map j *ᵥ h) := by
  rw [dotProduct_mulVec, dotProduct_comm]
  show ∑ k, h k * (u (j (f k)) / j (f k)) = ∑ k, h k * (c ᵥ* (derivation_matrix v f).map j) k
  exact Finset.sum_congr rfl fun k _ => by rw [derivation_embedding_linear_combination j v u c hu f k]

theorem eq_of_matrix_sums_eq {r : ℕ} (M : Matrix (Fin r) (Fin r) ℚ) (hM : M.det ≠ 0) (c d : Fin r → ℚ)
    (h : ∀ a, ∑ k, c k * M a k = ∑ k, M a k * d k) : c = d := by
  refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hM (funext fun a => ?_))
  have e : ∑ k, M a k * (c k - d k) = ∑ k, c k * M a k - ∑ k, M a k * d k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  show ∑ k, M a k * (c k - d k) = 0
  rw [e, h a, sub_self]

theorem exists_prime_power_fiber_scaling_1 {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) (S : Finset X.K) :
    ∃ Φ : Finset X.K, X.PrimePowerFiberScaling Φ ∧ ∀ f ∈ S, f ≠ 0 → f ∈ Φ := by
  classical
  have hT : ∀ i, X.T i ≠ 0 ∧ X.T i ≠ -1 := by
    intro i
    have h := X.basis.1.transcendental i
    refine ⟨fun h0 => h (h0 ▸ isAlgebraic_zero), fun h1 => h ?_⟩
    rw [h1]
    simpa using isAlgebraic_algebraMap (R := X.κ) (A := X.K) (-1)
  let Φ := (S ∪ Finset.univ.biUnion fun i => ({X.T i, 1 + X.T i, 1 + (X.T i)⁻¹} : Finset X.K)).filter (· ≠ 0)
  refine ⟨Φ, ⟨fun f hf => (Finset.mem_filter.1 hf).2, fun i => ?_⟩,
    fun f hf h0 => Finset.mem_filter.2 ⟨Finset.mem_union_left _ hf, h0⟩⟩
  have mem : ∀ y ∈ ({X.T i, 1 + X.T i, 1 + (X.T i)⁻¹} : Finset X.K), y ≠ 0 → y ∈ Φ := fun y hy h0 =>
    Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩), h0⟩
  obtain ⟨h0, h1⟩ := hT i
  refine ⟨mem _ (by simp) h0, mem _ (by simp) fun h => h1 (by linear_combination h), mem _ (by simp) fun h => h1 ?_⟩
  field_simp at h
  linear_combination h

end w_arith.V.weighted_order_bound.is_surjective_mod_prime.SiegelGeneratorStep

namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime
open Module AbcStatement_1 Filter Matrix w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion w_arith.V.weighted_order_bound.is_surjective_mod_prime.SiegelGeneratorStep

theorem prime_absolute_value_condition_holds_3 : arithmetic_polynomial_of_padic_section := by
  intro values adjoin finite_submodule_data presentation_relation scaled_span_pow_mul_mem local_exponent_sum_sub_correction 𝒮 X Φ r v μ hΦ wed_100 ⟨θ, hθ, h_loc_24452⟩
  classical
  obtain ⟨-, -, -, h_arg_1356, -, h_arg_7903, -, h_arg_481⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Fin r → X.K, der_108 v f₀ ≠ 0 := by
    obtain ⟨i, hi⟩ := h_loc_24452.exists
    obtain ⟨f, -, -, hf, -⟩ := hi none
    exact ⟨f, hf⟩
  have hB₀ := det_map_derivation_matrix_ne_zero X.ι v f₀ hf₀
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin r → 𝒮.𝔸.L, (derivation_matrix v f₀).map X.ι *ᵥ c₀ = θ :=
    ⟨((derivation_matrix v f₀).map X.ι)⁻¹ *ᵥ θ, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB₀), one_mulVec]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c₀ i₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hθ (by rw [← hc₀, show c₀ = 0 from funext h, mulVec_zero])
  obtain ⟨X', j, g, hj, hg, hgen⟩ := adjoin 𝒮 X (Fin r) fun k => c₀ k / c₀ i₀
  have hg₁ : g i₀ = 1 := X'.ι.injective (by rw [hg, map_one, div_self hi₀])
  have h_loc_17017 : c₀ = c₀ i₀ • fun k => X'.ι (g k) := funext fun k => by
    show c₀ k = c₀ i₀ * X'.ι (g k)
    rw [hg]
    field_simp
  have h_loc_24374 : ∀ (f : Fin r → X.K) (h : Fin r → X'.K), (derivation_matrix v f).map X.ι *ᵥ (fun k => X'.ι (h k)) =
      fun a => X'.ι (((derivation_matrix v f).map j *ᵥ h) a) := by
    intro f h
    funext a
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hj]
  obtain ⟨W, hW, hsurj, hinv⟩ := finite_submodule_data 𝒮 X X' j r v hj wed_100.1
  have hA₀ := det_map_derivation_matrix_ne_zero j v f₀ hf₀
  have h_loc_462 : ∀ y : Fin r → X'.K, ∃ u ∈ W, ∀ k, u (j (f₀ k)) / j (f₀ k) = y k := by
    intro y
    obtain ⟨u, hu, h_loc_24253⟩ := hsurj (y ᵥ* ((derivation_matrix v f₀).map j)⁻¹)
    refine ⟨u, hu, fun k => ?_⟩
    rw [derivation_embedding_linear_combination j v u _ h_loc_24253, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA₀), vecMul_one]
  have hsep : ∀ u ∈ W, (∀ k, u (j (f₀ k)) / j (f₀ k) = 0 ∧ u (g k) = 0) → u = 0 := by
    intro u hu h
    obtain ⟨-, c, hc⟩ := (hW.mem_iff u).1 hu
    have hc0 : c = 0 := eq_zero_of_vecMul_eq_zero hA₀ (funext fun k => by
      rw [← derivation_embedding_linear_combination j v u c hc]
      exact (h k).1)
    exact hgen u (fun x => by simp [hc, hc0]) fun k => (h k).2
  obtain ⟨exists_uniform_power_eq, cn, b, h_loc_16199, uniform_point_valuation_bound, hb, hlo_136, h_loc_2629, exists_det_difference_representation, complex_function_pairing, h_loc_1568, dif_105⟩ :=
    presentation_relation X'.K (Fin r) W (fun k => j (f₀ k)) g (hinv wed_100) ⟨i₀, hg₁⟩ h_loc_462 hsep
  have h_loc_5765 : ∀ u ∈ W, ∀ x ∈ X'.κ, u x = 0 := fun u hu => ((hW.mem_iff u).1 hu).1
  have h_loc_25122 : ∀ x, b x ∈ W := fun x => hlo_136 ▸ Submodule.subset_span ⟨x, rfl⟩
  let e := Fintype.equivFin ((Fin exists_uniform_power_eq ⊕ Fin cn) ⊕ Unit)
  have h_loc_12334 : Submodule.span X'.K (Set.range fun a => b (e.symm a)) = W := by
    rw [← hlo_136]
    exact congrArg _ (e.symm.surjective.range_comp b)
  have h_loc_23269 : X'.SeparatedBasisData fun a => b (e.symm a) := ⟨fun a => h_loc_5765 _ (h_loc_25122 _), hb.comp _ e.symm.injective⟩
  obtain ⟨good, hlo_168⟩ : ∃ good : Finset (Fin r → Φ), ∀ F, F ∈ good ↔ der_108 v (fun k => (F k : X.K)) ≠ 0 :=
    ⟨Finset.univ.filter fun F => der_108 v (fun k => (F k : X.K)) ≠ 0, fun F => by simp⟩
  obtain ⟨pol_113, constantH_1⟩ : ∃ pol_113 : (Fin r → Φ) → Fin r → X'.K, ∀ F ∈ good,
      (derivation_matrix v fun k => (F k : X.K)).map j *ᵥ pol_113 F = (derivation_matrix v f₀).map j *ᵥ g :=
    ⟨fun F => ((derivation_matrix v fun k => (F k : X.K)).map j)⁻¹ *ᵥ ((derivation_matrix v f₀).map j *ᵥ g), fun F hF => by
      dsimp only
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_map_derivation_matrix_ne_zero j v _ ((hlo_168 F).1 hF))),
        one_mulVec]⟩
  obtain ⟨𝒯, h_arg_3353⟩ : ∃ 𝒯 : Finset ((Fin r → X'.K) × (Fin r → X'.K)),
      ∀ p, p ∈ 𝒯 ↔ ∃ F ∈ good, ((fun k => j (F k : X.K)), pol_113 F) = p := ⟨good.image _, fun p => Finset.mem_image⟩
  obtain ⟨Φ', h_analytic_55, hsub⟩ := exists_prime_power_fiber_scaling_1 X' (Φ.image j ∪ 𝒯.biUnion fun p =>
    Finset.univ.biUnion fun kl : Fin r × Fin r => {p.2 kl.1 / p.2 kl.2, 1 + p.2 kl.1 / p.2 kl.2})
  have h_mem_1097 : ∀ f ∈ Φ, j f ∈ Φ' := fun f hf =>
    hsub _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)) ((map_ne_zero j).2 (hΦ.1 f hf))
  have h_mem_963 : ∀ p ∈ 𝒯, (∀ x, reflected_polynomial_derivation_bound p.1 p.2 (b x) = reflected_polynomial_derivation_bound (fun k => j (f₀ k)) g (b x)) ∧ ∀ k l,
      (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ') ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ') := by
    intro p hp
    refine ⟨fun x => ?_, fun k l => ?_⟩
    · obtain ⟨F, hF, rfl⟩ := (h_arg_3353 p).1 hp
      obtain ⟨-, c, hc⟩ := (hW.mem_iff (b x)).1 (h_loc_25122 x)
      exact (derivation_combination_map j v (b x) c hc _ (pol_113 F)).trans
        ((congrArg (c ⬝ᵥ ·) (constantH_1 F hF)).trans (derivation_combination_map j v (b x) c hc f₀ g).symm)
    · have mem : ∀ y ∈ ({p.2 k / p.2 l, 1 + p.2 k / p.2 l} : Finset X'.K), y = 0 ∨ y ∈ Φ' := fun y hy =>
        or_iff_not_imp_left.2 (hsub y (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨p, hp, Finset.mem_biUnion.2 ⟨(k, l), Finset.mem_univ _, hy⟩⟩)))
      exact ⟨mem _ (by simp), mem _ (by simp)⟩
  have h_loc_23921 : ∀ᶠ i in 𝒮.U, ∀ F ∈ good, (∀ a, 𝒮.𝔸.val i (θ a) = ∑ k,
      𝒮.𝔸.val i (((derivation_matrix v fun k => (F k : X.K)).map X.ι) a k) * 𝒮.𝔸.val i (c₀ i₀ * X'.ι (pol_113 F k))) ∧
      ((((derivation_matrix v fun k => (F k : X.K)).map X.ι).map (𝒮.𝔸.val i)).det ≠ 0) := by
    refine (Filter.eventually_all_finset good).2 fun F hF => ?_
    have h_loc_20848 : θ = (derivation_matrix v fun k => (F k : X.K)).map X.ι *ᵥ (c₀ i₀ • fun k => X'.ι (pol_113 F k)) :=
      calc θ = (derivation_matrix v f₀).map X.ι *ᵥ c₀ := hc₀.symm
        _ = (derivation_matrix v f₀).map X.ι *ᵥ (c₀ i₀ • fun k => X'.ι (g k)) := congrArg _ h_loc_17017
        _ = _ := by rw [mulVec_smul, mulVec_smul, h_loc_24374, h_loc_24374, constantH_1 F hF]
    obtain ⟨B, hB⟩ : ∃ B, B = (derivation_matrix v fun k => (F k : X.K)).map X.ι := ⟨_, rfl⟩
    rw [← hB] at h_loc_20848 ⊢
    have automorphic_norm_condition_holds : B.det ≠ 0 := hB ▸ det_map_derivation_matrix_ne_zero X.ι v _ ((hlo_168 F).1 hF)
    have prod_character_eq_character_sum_1 : ∀ᶠ i in 𝒮.U, ∀ a, 𝒮.𝔸.val i (∑ k, B a k * (c₀ i₀ * X'.ι (pol_113 F k))) =
        ∑ k, 𝒮.𝔸.val i (B a k * (c₀ i₀ * X'.ι (pol_113 F k))) :=
      Filter.eventually_all.2 fun a => (h_arg_7903 (Fin r) Finset.univ fun k => B a k * (c₀ i₀ * X'.ι (pol_113 F k))).mono
        fun i h => h.1
    have split_quotient_mul_reverse : ∀ᶠ i in 𝒮.U, ∀ a k, 𝒮.𝔸.val i (B a k * (c₀ i₀ * X'.ι (pol_113 F k))) =
        𝒮.𝔸.val i (B a k) * 𝒮.𝔸.val i (c₀ i₀ * X'.ι (pol_113 F k)) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun k => 𝒮.𝔸.val_mul _ _
    filter_upwards [prod_character_eq_character_sum_1, split_quotient_mul_reverse, h_arg_481 (Fin r) B, h_arg_1356 _ automorphic_norm_condition_holds] with i hs hm hd hn
    refine ⟨fun a => ?_, by rwa [← hd]⟩
    rw [h_loc_20848]
    show 𝒮.𝔸.val i (∑ k, B a k * (c₀ i₀ * X'.ι (pol_113 F k))) = _
    rw [hs a]
    exact Finset.sum_congr rfl fun k _ => hm a k
  have exi_115 : ∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ' ∧ X'.parametrization_support_condition i w (p.1 k) ∧
      rational_place_norm w (𝒮.𝔸.val i (c₀ i₀ * X'.ι (p.2 k))) ≤ bound 𝒮 μ i w := by
    filter_upwards [h_loc_24452, h_loc_23921] with i hi hl w
    obtain ⟨f, c, hfc, hf, h_cont_15⟩ := hi w
    let F : Fin r → Φ := fun k => ⟨f k, (hfc k).1⟩
    have hF : F ∈ good := (hlo_168 F).2 hf
    have hcd := eq_of_matrix_sums_eq _ (hl F hF).2 c (fun k => 𝒮.𝔸.val i (c₀ i₀ * X'.ι (pol_113 F k)))
      fun a => (h_cont_15 a).symm.trans ((hl F hF).1 a)
    refine ⟨((fun k => j (f k)), pol_113 F), (h_arg_3353 _).2 ⟨F, hF, rfl⟩, fun k => ⟨h_mem_1097 _ (hfc k).1, ?_, ?_⟩⟩
    · intro q hq hE
      show rational_place_norm w (𝒮.𝔸.val i (X'.ι (j (f k)))) = 1
      rw [hj]
      exact (hfc k).2.1 q hq hE
    · show rational_place_norm w (𝒮.𝔸.val i (c₀ i₀ * X'.ι (pol_113 F k))) ≤ _
      calc _ = rational_place_norm w (c k) := by rw [hcd]
        _ ≤ _ := (hfc k).2.2
  have h_loc_4271 := local_exponent_sum_sub_correction 𝒮 X' Φ' r exists_uniform_power_eq cn _ (fun k => j (f₀ k)) g b (fun a => b (e.symm a)) (c₀ i₀) μ 𝒯 h_analytic_55
    ⟨fun a => h_loc_5765 _ (h_loc_25122 a), hb⟩ h_loc_23269 hi₀ (by rw [hlo_136, h_loc_12334]) (by rw [hlo_136]; exact hinv wed_100) exists_det_difference_representation complex_function_pairing h_loc_1568
    dif_105 h_mem_963 exi_115
  have h_le_7551 := scaled_span_pow_mul_mem 𝒮 X X' j Φ Φ' r _ v (fun a => b (e.symm a)) hΦ h_analytic_55 h_mem_1097 wed_100.1 h_loc_23269 (by rw [h_loc_12334]; exact hW)
  refine ⟨X', Φ', exists_uniform_power_eq, fun a => b (.inl (.inl a)), by simpa using h_loc_16199, h_analytic_55, ⟨⟨fun a => h_loc_5765 _ (h_loc_25122 _),
    hb.comp _ (Sum.inl_injective.comp Sum.inl_injective)⟩, fun a a' => h_loc_2629 _ (Submodule.subset_span ⟨a, rfl⟩) _
      (Submodule.subset_span ⟨a', rfl⟩)⟩, ?_⟩
  have hn : ((cn : ℝ) + 2) ≤ 2 * r := by exact_mod_cast (by simpa using uniform_point_valuation_bound : cn + 2 ≤ 2 * r)
  have key : 2 * min μ (r * μ) ≤ (cn + 2) * μ := by
    rcases le_total 0 μ with h | h
    · have := min_le_left μ (r * μ)
      nlinarith [Nat.cast_nonneg (α := ℝ) cn]
    · have := min_le_right μ (r * μ)
      nlinarith
  unfold MonicPolynomialSystem.exists_large_parameter_threshold at h_le_7551 ⊢
  linarith

end w_arith.V.weighted_order_bound.is_surjective_mod_prime
