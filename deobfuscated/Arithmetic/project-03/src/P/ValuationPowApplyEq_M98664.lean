module
public import P.ValuationProductDifferenceLe_M81352
public import P.ValuedFieldCriterion_M21370

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual IntermediateField Filter
open scoped NNReal

namespace rational_exponent_condition

variable {F : Type} [Field F] [Algebra base_field F]

theorem point_comp_pow (G : FieldPointFunctor F) {ν : F →ₐ[base_field] F} {q : ℕ} (hν : G.pt ν = q • G.pt (AlgHom.id base_field F))
    {Ω : Type} [Field Ω] [Algebra base_field Ω] (x : F →ₐ[base_field] Ω) (n : ℕ) :
    G.pt (x.comp (ν ^ n)) = q ^ n • G.pt x := by
  induction n generalizing x with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ n ih =>
    have h : x.comp (ν ^ (n + 1)) = (x.comp ν).comp (ν ^ n) := by
      rw [pow_succ', AlgHom.comp_assoc]; rfl
    rw [h, ih, ← G.map_pt, hν, map_nsmul, G.map_pt, AlgHom.comp_id, smul_smul, ← pow_succ]

theorem iterate_fixed_translation (G : FieldPointFunctor F) {Ψ : Type} [Field Ψ] [Algebra base_field Ψ] (τ : Ψ ≃ₐ[base_field] Ψ) (c : F →ₐ[base_field] Ψ)
    (D : G.P Ψ) (hc : G.pt ((τ : Ψ →ₐ[base_field] Ψ).comp c) = G.pt c + D) (hD : G.map (τ : Ψ →ₐ[base_field] Ψ) D = D) (k : ℕ) :
    G.pt (((τ ^ k : Ψ ≃ₐ[base_field] Ψ) : Ψ →ₐ[base_field] Ψ).comp c) = G.pt c + k • D := by
  induction k with
  | zero =>
    have h : ((τ ^ 0 : Ψ ≃ₐ[base_field] Ψ) : Ψ →ₐ[base_field] Ψ).comp c = c := by ext y; simp
    rw [h, zero_smul, add_zero]
  | succ k ih =>
    have h : ((τ ^ (k + 1) : Ψ ≃ₐ[base_field] Ψ) : Ψ →ₐ[base_field] Ψ).comp c =
        (τ : Ψ →ₐ[base_field] Ψ).comp (((τ ^ k : Ψ ≃ₐ[base_field] Ψ) : Ψ →ₐ[base_field] Ψ).comp c) := by
      ext y; simp [pow_succ', AlgEquiv.mul_apply]
    rw [h, ← G.map_pt, ih, map_add, G.map_pt, hc, map_nsmul, hD, succ_nsmul]
    abel

theorem valuation_pow_apply_eq {Ψ : Type} [Field Ψ] [Algebra base_field Ψ] (W : Valuation Ψ ℝ≥0) (τ : Ψ ≃ₐ[base_field] Ψ) {ρ : ℝ≥0}
    (hρ : ρ < 1) (h : ∀ f, W (τ f - f) ≤ ρ * W f) (k : ℕ) (y : Ψ) : W ((τ ^ k) y) = W y := by
  have one : ∀ y, W (τ y) = W y := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hlt : W (τ y - y) < W y := (h y).trans_lt (mul_lt_of_lt_one_left (W.pos_iff.2 hy) hρ)
      calc W (τ y) = W ((τ y - y) + y) := by rw [sub_add_cancel]
        _ = W y := W.map_add_eq_of_lt_right hlt
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, one, ih]

theorem ring_condition_of_valuation_conditions (hR : not_valued_embedding_of_close_generators) (hL : valuation_closeness_of_adjoin_eq_top) : ring_structure_condition := by
  intro K hP local_measure_eq h_loc_24323 hT hC F _ _ G s g Ω _ _ w₀ a a' ν m η hm hν hfix hch ha ha' h_loc_18716 f hf
  obtain ⟨T, hme_102⟩ := hch
  have basis := hme_102.frame.basis
  obtain ⟨Ψ, _, _, W, c, e, τ, ρ, hW, h_loc_4569, hme_109, hcc, h_loc_487, h_loc_6168, hρ, h_loc_14146⟩ := h_loc_18716
  have h_loc_22607 : ∀ n z, η ((ν ^ n) z) = η z := by
    intro n; induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [pow_succ, AlgHom.mul_apply, ih]; exact DFunLike.congr_fun hfix z
  have h_loc_17487 : ∀ z, W (e z) = w₀ z := fun z => DFunLike.congr_fun h_loc_4569 z
  have h_loc_9336 : ∀ y : F →ₐ[base_field] Ω, map_of_equiv_add_smul w₀ y = η → ∀ n, map_of_equiv_add_smul w₀ (y.comp (ν ^ n)) = η := fun y hy n =>
    Valuation.ext fun z => (DFunLike.congr_fun hy ((ν ^ n) z)).trans (h_loc_22607 n z)
  have h_loc_11977 : ∀ (k : ℕ) z, (τ ^ k) (e z) = e z := by
    intro k; induction k with
    | zero => intro z; rfl
    | succ k ih => intro z; rw [pow_succ', AlgEquiv.mul_apply, ih, h_loc_487]
  have h_loc_11737 : ∀ (k : ℕ) (y : F →ₐ[base_field] Ω), ((τ ^ k : Ψ ≃ₐ[base_field] Ψ) : Ψ →ₐ[base_field] Ψ).comp (e.comp y) = e.comp y :=
    fun k y => AlgHom.ext fun z => h_loc_11977 k (y z)
  have h_loc_18211 : G.pt ((τ : Ψ →ₐ[base_field] Ψ).comp c) = G.pt c + (G.pt (e.comp a') - G.pt (e.comp a)) := by
    rw [h_loc_6168, map_sub, G.map_pt, G.map_pt]
  have hD : G.map (τ : Ψ →ₐ[base_field] Ψ) (G.pt (e.comp a') - G.pt (e.comp a)) = G.pt (e.comp a') - G.pt (e.comp a) := by
    rw [map_sub, G.map_pt, G.map_pt]
    rw [show (τ : Ψ →ₐ[base_field] Ψ).comp (e.comp a') = e.comp a' from h_loc_11737 1 a',
      show (τ : Ψ →ₐ[base_field] Ψ).comp (e.comp a) = e.comp a from h_loc_11737 1 a]
  obtain ⟨Φ, _, _, γ, α, h_ne_170⟩ := (hP F F).1 g T basis
  obtain ⟨ι, hι⟩ := G.neg
  have h_loc_21807 : ∀ {Ω' : Type} [Field Ω'] [Algebra base_field Ω'] (x : F →ₐ[base_field] Ω'), G.pt (x.comp ι) = -G.pt x := by
    intro Ω' _ _ x; rw [← G.map_pt, hι, map_neg, G.map_pt, AlgHom.comp_id]
  have h_loc_11202 : ∀ y, ι (ι y) = y := fun y =>
    DFunLike.congr_fun (G.injective (ι.comp ι) (AlgHom.id base_field F) (by rw [h_loc_21807, hι, neg_neg])) y
  have h_loc_18604 := ((hP F F).2 Φ γ α).2.1.1 h_ne_170
  have h_loc_25113 := ((hP F F).2 Φ γ α).1 h_loc_18604.1
  have h_loc_17738 : compatible_field_embeddings (α.comp ι) γ := by
    intro n x hx
    exact h_loc_25113 n (ι ∘ x) (hx.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 (ι : F →+* F).injective))
  have mem_adjoin_iff_exists_preimage : Set.range (α.comp ι) = Set.range α := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact ⟨ι z, rfl⟩
    · rintro ⟨z, rfl⟩; exact ⟨ι z, by simp [h_loc_11202]⟩
  have h_loc_5117 : independent_embeddings (α.comp ι) γ :=
    ((hP F F).2 Φ (α.comp ι) γ).2.1.2 ⟨h_loc_17738, by rw [mem_adjoin_iff_exists_preimage, Set.union_comm]; exact h_loc_18604.2⟩
  obtain ⟨τ₀, -, h_arg_7370, h_loc_6163⟩ := hT F G s g T F Φ (α.comp ι) γ (AlgHom.id base_field F) basis h_loc_5117
  have h_loc_21747 : G.pt ((τ₀ : Φ →ₐ[base_field] Φ).comp (α.comp ι)) = G.pt γ - G.pt α := by
    rw [h_loc_6163, h_loc_21807, AlgHom.comp_id]; abel
  have gen : adjoin base_field (Set.range ((τ₀ : Φ →ₐ[base_field] Φ).comp (α.comp ι)) ∪ Set.range γ) = ⊤ :=
    (((hP F F).2 Φ _ γ).2.1.1 h_arg_7370).2
  have lift : ∀ y : F →ₐ[base_field] Ω, ∃ l : Φ →ₐ[base_field] Ψ, l.comp γ = c ∧ l.comp α = e.comp y := fun y =>
    ((hP F F).2 Ψ c (e.comp y)).2.2 Φ γ α h_ne_170
      ((local_measure_eq F F Ψ c (e.comp y) s W hW fun n x h e' => hme_109 n x h (y ∘ e')).2.2 g hcc)
  choose L h_arg_4726 h_loc_19496 using lift
  have key : ∀ y : F →ₐ[base_field] Ω, map_of_equiv_add_smul w₀ y = η → valuation_compatible s (map_of_equiv_add_smul W (L y)) ∧ IndependentTriple s (map_of_equiv_add_smul W (L y)) γ α ∧
      map_of_equiv_add_smul (map_of_equiv_add_smul W (L y)) γ = map_of_equiv_add_smul W c ∧ map_of_equiv_add_smul (map_of_equiv_add_smul W (L y)) α = η := by
    intro y hy
    have h_loc_24560 : ∀ z, L y (γ z) = c z := fun z => DFunLike.congr_fun (h_arg_4726 y) z
    have h_loc_15038 : ∀ z, L y (α z) = e (y z) := fun z => DFunLike.congr_fun (h_loc_19496 y) z
    refine ⟨⟨fun c' => (congrArg W ((L y).commutes c')).trans (hW.1 c'), fun x => hW.2 (L y x)⟩, ?_,
      Valuation.ext fun z => congrArg W (h_loc_24560 z),
      Valuation.ext fun z => (congrArg W (h_loc_15038 z)).trans ((h_loc_17487 _).trans (DFunLike.congr_fun hy z))⟩
    intro n x hx e'
    have h1 := hme_109 n x (fun cc => (congrArg W (h_loc_24560 _)).symm.trans (hx cc)) (y ∘ e')
    show W (L y (∑ i, γ (x i) * α (e' i))) = Finset.univ.sup fun i => W (L y (α (e' i)))
    simp only [map_sum, map_mul, h_loc_24560, h_loc_15038]
    exact h1
  have shifted_index : ∀ y : F →ₐ[base_field] Ω, map_of_equiv_add_smul w₀ y = η → map_of_equiv_add_smul W (L y) = map_of_equiv_add_smul W (L a) := by
    intro y hy
    have mem_level_three_of_related := key a ha
    have eventually_residue_span_bound := key y hy
    exact h_loc_24323 F F Φ γ α s (map_of_equiv_add_smul W (L a)) mem_level_three_of_related.1 g (map_of_equiv_add_smul W (L y)) eventually_residue_span_bound.1 h_ne_170 (by rw [mem_level_three_of_related.2.2.1]; exact hcc) mem_level_three_of_related.2.1
      eventually_residue_span_bound.2.1 (by rw [eventually_residue_span_bound.2.2.1, mem_level_three_of_related.2.2.1]) (by rw [eventually_residue_span_bound.2.2.2, mem_level_three_of_related.2.2.2])
  have h_loc_24560 : ∀ (y : F →ₐ[base_field] Ω) z, L y (γ z) = c z := fun y z => DFunLike.congr_fun (h_arg_4726 y) z
  have h_loc_15038 : ∀ (y : F →ₐ[base_field] Ω) z, L y (α z) = e (y z) := fun y z => DFunLike.congr_fun (h_loc_19496 y) z
  have lval : ∀ n, map_of_equiv_add_smul W (L (a.comp (ν ^ n))) = map_of_equiv_add_smul W (L a) := fun n => shifted_index _ (h_loc_9336 a ha n)
  have h_loc_4248 : ∀ n, map_of_equiv_add_smul W (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[base_field] Ψ) : Ψ →ₐ[base_field] Ψ).comp (L (a'.comp (ν ^ n)))) =
      map_of_equiv_add_smul W (L a) := fun n => (Valuation.ext fun z =>
        valuation_pow_apply_eq W τ hρ h_loc_14146 ((s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) z)).trans (shifted_index _ (h_loc_9336 a' ha' n))
  have h_loc_4195 : ∀ k : Φ →ₐ[base_field] Ψ, G.pt (k.comp ((τ₀ : Φ →ₐ[base_field] Φ).comp (α.comp ι))) =
      G.pt (k.comp γ) - G.pt (k.comp α) := fun k => by rw [← G.map_pt, h_loc_21747, map_sub, G.map_pt, G.map_pt]
  have agree : ∀ n z, (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[base_field] Ψ) : Ψ →ₐ[base_field] Ψ).comp (L (a'.comp (ν ^ n))))
      ((τ₀ : Φ →ₐ[base_field] Φ).comp (α.comp ι) z) = L (a.comp (ν ^ n)) ((τ₀ : Φ →ₐ[base_field] Φ).comp (α.comp ι) z) := by
    intro n z
    refine DFunLike.congr_fun (G.injective
      ((((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[base_field] Ψ) : Ψ →ₐ[base_field] Ψ).comp (L (a'.comp (ν ^ n)))).comp
        ((τ₀ : Φ →ₐ[base_field] Φ).comp (α.comp ι)))
      ((L (a.comp (ν ^ n))).comp ((τ₀ : Φ →ₐ[base_field] Φ).comp (α.comp ι))) ?_) z
    rw [h_loc_4195, h_loc_4195, AlgHom.comp_assoc, h_arg_4726, AlgHom.comp_assoc, h_loc_19496, h_loc_11737, h_arg_4726, h_loc_19496, iterate_fixed_translation G τ c _ h_loc_18211 hD,
      ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, point_comp_pow G hν, point_comp_pow G hν, smul_sub]
    abel
  have conv := hL Φ Ψ W (map_of_equiv_add_smul W (L a)) (fun n => L (a.comp (ν ^ n)))
    (fun n => ((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[base_field] Ψ) : Ψ →ₐ[base_field] Ψ).comp (L (a'.comp (ν ^ n))))
    _ lval h_loc_4248 gen (by
      rintro y (⟨z, rfl⟩ | ⟨z, rfl⟩) ε hε
      · exact Eventually.of_forall fun n => by
          beta_reduce
          rw [agree n z, sub_self, map_zero]
          exact zero_le
      · have hcz : W (c z) + 1 ≠ 0 := by positivity
        obtain ⟨n₀, hn₀⟩ := hC Ψ s W τ ρ (ε / (W (c z) + 1)) hW hρ (div_pos hε (by positivity)) h_loc_14146
        refine eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩
        have e2 : (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[base_field] Ψ) : Ψ →ₐ[base_field] Ψ).comp (L (a'.comp (ν ^ n)))) (γ z) =
            (τ ^ s.p ^ (m * n)) (c z) := by
          rw [pow_mul]
          show (τ ^ (s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) (γ z)) = _
          rw [h_loc_24560]
        beta_reduce
        rw [e2, h_loc_24560]
        calc _ ≤ ε / (W (c z) + 1) * W (c z) := hn₀ (m * n) (hn.trans (Nat.le_mul_of_pos_left n hm)) (c z)
          _ ≤ ε / (W (c z) + 1) * (W (c z) + 1) := by gcongr; exact le_add_of_nonneg_right zero_le_one
          _ = ε := div_mul_cancel₀ ε hcz)
  have close : ∀ᶠ n in atTop, ∀ i, w₀ (a ((ν ^ n) (T i)) - a' ((ν ^ n) (T i))) < 1 := by
    rw [eventually_all]; intro i
    filter_upwards [conv (α (T i)) (1 / 2) (by norm_num)] with n hn
    have e1 : L (a.comp (ν ^ n)) (α (T i)) = e (a ((ν ^ n) (T i))) := h_loc_15038 _ _
    have e2 : (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[base_field] Ψ) : Ψ →ₐ[base_field] Ψ).comp (L (a'.comp (ν ^ n)))) (α (T i)) =
        e (a' ((ν ^ n) (T i))) := by
      show (τ ^ (s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) (α (T i))) = _
      rw [h_loc_15038]; exact h_loc_11977 _ _
    beta_reduce at hn
    rw [e1, e2, ← map_sub, h_loc_17487] at hn
    rw [Valuation.map_sub_swap]
    exact hn.trans_lt (by norm_num)
  obtain ⟨n, hn⟩ := close.exists
  have pow_dvd_of_mem_sup_span : IntegralValuationPresentation s.v η (fun i => (ν ^ n) (T i)) := by
    intro P
    rw [← MvPolynomial.comp_aeval_apply, h_loc_22607]
    exact hme_102.pow_dvd_of_mem_sup_span P
  have indep : AlgebraicIndependent base_field (fun i => (ν ^ n) (T i)) := by
    rw [algebraicIndependent_iff]
    intro P hP0
    by_contra eva_108
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 eva_108
    have h := pow_dvd_of_mem_sup_span P
    rw [hP0, map_zero] at h
    have hle : s.v (P.coeff d) ≤ 0 :=
      (Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)).trans h.symm.le
    exact hd ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  exact hR F Ω s η w₀ a a' g _ (((K.dual_intermediate_valuation_restriction base_field F g T).2.2 basis).2.1 _ indep) pow_dvd_of_mem_sup_span ha hn f hf

end rational_exponent_condition

public theorem valuation_ring_criterion : ring_structure_condition := rational_exponent_condition.ring_condition_of_valuation_conditions rational_exponent_condition.valuation_field_comparison_10 rational_exponent_condition.valued_field_criterion

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
