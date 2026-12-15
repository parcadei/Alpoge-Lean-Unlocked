import P.ValuationGrowthHypotheses_M42263

noncomputable section

namespace w_arith.SmoothCurve_1



namespace field_closure_of_valuation
open PolynomialLinearAlgebra_1 Module KaehlerDifferential PiTensorProduct IntermediateField
open scoped TensorProduct

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem valuation_parameter_of_differential_ne_zero [PerfectField k]
    (hfin : ∀ φ : K, Transcendental k φ → FiniteDimensional k⟮φ⟯ K) (t : K)
    (ht : Function.Bijective fun s : K => s • D k K t) (z : K) (hz : D k K z ≠ 0) :
    valuation_tuple_condition k z := by
  have trace_bound_of_entry_bounds : Transcendental k z := by
    intro halg
    have hint := halg.isIntegral
    have hsep : (minpoly k z).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hint)
    have h1 := (D k K).map_aeval (minpoly k z) z
    rw [minpoly.aeval, map_zero] at h1
    exact hz ((smul_eq_zero.mp h1.symm).resolve_left
      (hsep.aeval_derivative_ne_zero (minpoly.aeval k z)))
  refine ⟨trace_bound_of_entry_bounds, ?_⟩
  have := hfin z trace_bound_of_entry_bounds
  obtain ⟨c, hc⟩ := ht.2 (D k K z)
  simp only at hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hz hc.symm
  have hz' : D k⟮z⟯ K z = 0 := by
    exact (D k⟮z⟯ K).map_algebraMap (⟨z, mem_adjoin_simple_self k z⟩ : k⟮z⟯)
  have house_zero_2 : ∀ ω : Ω[K⁄k⟮z⟯], ω = 0 := by
    intro ω
    obtain ⟨η, rfl⟩ := KaehlerDifferential.map_surjective k k⟮z⟯ K ω
    obtain ⟨s, rfl⟩ := ht.2 η
    have : s • D k K t = (s * c⁻¹) • D k K z := by
      rw [← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    simp only
    rw [this, LinearMap.map_smul, KaehlerDifferential.map_D, Algebra.algebraMap_self_apply, hz',
      smul_zero]
  have : Subsingleton Ω[K⁄k⟮z⟯] := ⟨fun a b => by rw [house_zero_2 a, house_zero_2 b]⟩
  have : Algebra.FormallyUnramified k⟮z⟯ K := Algebra.FormallyUnramified.mk inferInstance
  exact Algebra.FormallyUnramified.isSeparable k⟮z⟯ K

theorem differential_multiple_of_generators (A : Subalgebra k K) (W : ValuationSubring K)
    (h_le_4083 : (A : Set K) ⊆ W) (ω : Ω[K⁄k]) (s : Set A) (hs : Algebra.adjoin k s = ⊤)
    (hg : ∀ g ∈ s, ∃ a ∈ W, D k K (g : K) = a • ω) (x : A) :
    ∃ a ∈ W, D k K (x : K) = a • ω := by
  have hx : x ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hg x hx
  | algebraMap r => exact ⟨0, W.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    exact ⟨a + b, add_mem ha hb, by rw [Subalgebra.coe_add, map_add, hxa, hyb, add_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨(x : K) * b + (y : K) * a,
      add_mem (mul_mem (h_le_4083 x.2) hb) (mul_mem (h_le_4083 y.2) ha), ?_⟩
    rw [Subalgebra.coe_mul, Derivation.leibniz, hxa, hyb, smul_smul, smul_smul, add_smul]

theorem differential_mem_local_span (A : Subalgebra k K) (W : ValuationSubring K) (ω : Ω[K⁄k])
    (h_loc_8341 : ∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A)
    (hA : ∀ x ∈ A, ∃ a ∈ W, D k K x = a • ω) (u : K) (hu : u ∈ W) :
    ∃ a ∈ W, D k K u = a • ω := by
  obtain ⟨s, hs, wed_100, finite_family_of_valuation_bound⟩ := h_loc_8341 u hu
  obtain ⟨a, ha, h1⟩ := hA _ finite_family_of_valuation_bound
  obtain ⟨b, hb, h2⟩ := hA _ hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at wed_100
  have h_mem_1493 : s⁻¹ ∈ W := by
    rw [← W.valuation_le_one_iff, map_inv₀, wed_100, inv_one]
  refine ⟨s⁻¹ * (a - u * b), mul_mem h_mem_1493 (sub_mem ha (mul_mem hu hb)), ?_⟩
  rw [Derivation.leibniz, h2] at h1
  have h3 : s • D k K u = (a - u * b) • ω := by
    rw [sub_smul, ← h1, smul_smul]
    abel
  calc D k K u = s⁻¹ • s • D k K u := by rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
    _ = _ := by rw [h3, smul_smul]

end field_closure_of_valuation

namespace field_closure_of_valuation
open PolynomialLinearAlgebra_1 Module KaehlerDifferential PiTensorProduct IntermediateField
open scoped TensorProduct

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem exists_witt_coefficients_of_support_bound (t : K) (ht : Function.Bijective fun s : K => s • D k K t)
    (A : Subalgebra k K) (W : ValuationSubring K) (hA : AffineDedekindModel A) (h_le_4083 : (A : Set K) ⊆ W)
    (h_loc_8341 : ∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A) :
    ∃ z ∈ A, D k K z ≠ 0 ∧ ∀ u ∈ W, ∃ a ∈ W, D k K u = a • D k K z := by
  have h_loc_9617 : D k K t ≠ 0 := fun h => one_ne_zero (ht.1
    (show (1 : K) • D k K t = (0 : K) • D k K t by rw [h, smul_zero, smul_zero]))
  choose c hc using fun u : K => ht.2 (D k K u)
  simp only at hc
  have := hA.finiteType
  have := hA.fraction
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  by_cases hex : ∃ g ∈ s, c (g : K) ≠ 0
  · obtain ⟨symmetric_shear_conjugation, hg0, eva_108⟩ := hex
    obtain ⟨i, his, hmax⟩ :=
      s.exists_max_image (fun g : A => W.valuation (c (g : K))) ⟨symmetric_shear_conjugation, hg0⟩
    have hci : c (i : K) ≠ 0 := by
      intro h0
      have := hmax symmetric_shear_conjugation hg0
      simp only [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
      exact eva_108 this
    refine ⟨i, i.2, by rw [← hc]; exact smul_ne_zero hci h_loc_9617, ?_⟩
    refine differential_mem_local_span A W _ h_loc_8341 (fun x hx => ?_)
    refine differential_multiple_of_generators A W h_le_4083 (D k K (i : K)) (s : Set A) hs (fun g hg => ?_) ⟨x, hx⟩
    refine ⟨c g / c i, ?_, ?_⟩
    · rw [← W.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax g hg) zero_le
    · rw [← hc g, ← hc i, smul_smul, div_mul_cancel₀ _ hci]
  · push Not at hex
    have h0 := differential_multiple_of_generators A W h_le_4083 0 (s : Set A) hs
      (fun g hg => ⟨0, W.zero_mem, by rw [← hc, hex g hg, zero_smul, smul_zero]⟩)
    exfalso
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := A) t
    have hy0 : (y : K) ≠ 0 := by
      intro h
      exact nonZeroDivisors.ne_zero hy (Subtype.ext h)
    have hx0 : D k K (x : K) = 0 := by
      obtain ⟨a, -, ha⟩ := h0 x
      rw [ha, smul_zero]
    have h_loc_1219 : D k K (y : K) = 0 := by
      obtain ⟨a, -, ha⟩ := h0 y
      rw [ha, smul_zero]
    have h_loc_3433 : t * (y : K) = x := by
      rw [← hxy]
      exact div_mul_cancel₀ _ hy0
    have := congrArg (D k K) h_loc_3433
    rw [Derivation.leibniz, h_loc_1219, hx0, smul_zero, zero_add] at this
    exact h_loc_9617 ((smul_eq_zero.mp this).resolve_left hy0)

end field_closure_of_valuation

theorem field_closure_of_valuation : local_bound_condition_4 := by
  intro G TupleClosureAxioms k K _ _ _ _ hK A W hA h_le_4083
  obtain ⟨hfin, ⟨t, ht⟩, hbij⟩ := G.finite_index_condition_42 k K hK
  have h_loc_8341 := ((G.dedekind_condition_7 K A.toSubring hA.is_dedekind_domain hA.fraction).2.2 W h_le_4083).1
  obtain ⟨z, h_analytic_18, h_loc_8439, hz⟩ := field_closure_of_valuation.exists_witt_coefficients_of_support_bound t (hbij t ht) A W hA h_le_4083 h_loc_8341
  have hsep := field_closure_of_valuation.valuation_parameter_of_differential_ne_zero hfin t (hbij t ht) z h_loc_8439
  refine ⟨z, h_analytic_18, hsep, fun m s => ?_⟩
  obtain ⟨hb, height_bound_prod⟩ := TupleClosureAxioms k K hK z m hsep
  constructor
  · intro hmem
    have key : ∀ ω ∈ differential_tensor_span k m (W : Set K),
        ∃ w ∈ W, ω = w • exists_joint_modular_model k m (KaehlerDifferential.D k K z) := by
      intro ω hω
      induction hω using Submodule.span_induction with
      | mem ω hω =>
        obtain ⟨c, hc, u, hu, rfl⟩ := hω
        choose a ha hau using fun i => hz (u i) (hu i)
        refine ⟨c * ∏ i, a i, mul_mem hc (prod_mem fun i _ => ha i), ?_⟩
        rw [show (fun i => KaehlerDifferential.D k K (u i)) =
          fun i => a i • KaehlerDifferential.D k K z from funext hau, height_bound_prod, smul_smul]
      | zero => exact ⟨0, W.zero_mem, (zero_smul _ _).symm⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb', rfl⟩ := hy
        exact ⟨a + b, add_mem ha hb', (add_smul _ _ _).symm⟩
      | smul r x _ hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        refine ⟨algebraMap k K r * a, mul_mem (h_le_4083 (A.algebraMap_mem r)) ha, ?_⟩
        rw [← smul_smul, algebraMap_smul]
    obtain ⟨w, hw, he⟩ := key _ hmem
    have hlo_119 : s = w := hb.1 he
    exact hlo_119 ▸ hw
  · intro hs
    exact Submodule.subset_span ⟨s, hs, fun _ => z, fun _ => h_le_4083 h_analytic_18, rfl⟩

end w_arith.SmoothCurve_1
