import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace int_105

theorem const {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (exists_map_of_projective_relations : Ari_101)
    (hK : SmoothCurve_1.IsFunctionField_1 F K) (d : Derivation F K K) (hd : d ≠ 0) (x : K)
    (hx : d x = 0) : ∃ c : F, algebraMap F K c = x := by
  by_cases ha : IsAlgebraic F x
  · exact hK.2 x ha
  exfalso
  apply hd
  obtain ⟨hfin, -, hbij⟩ := exists_map_of_projective_relations.valuation_growth_of_transcendental F K hK.1
  have : FiniteDimensional F⟮x⟯ K := hfin x ha
  have : CharZero F⟮x⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective
  have : Algebra.IsSeparable F⟮x⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hs : SmoothCurve_1.valuation_tuple_condition F x := ⟨ha, inferInstance⟩
  ext y
  obtain ⟨s, hs'⟩ := (hbij x hs).2 (KaehlerDifferential.D F K y)
  have hs'' : s • KaehlerDifferential.D F K x = KaehlerDifferential.D F K y := hs'
  rw [Derivation.zero_apply]
  calc d y = d.liftKaehlerDifferential (KaehlerDifferential.D F K y) :=
        (d.liftKaehlerDifferential_comp_D y).symm
    _ = d.liftKaehlerDifferential (s • KaehlerDifferential.D F K x) := by rw [hs'']
    _ = s • d x := by rw [map_smul, d.liftKaehlerDifferential_comp_D]
    _ = 0 := by rw [hx, smul_zero]

theorem exists_common_field_of_same_relations {F K : Type} [Field F] [Field K] [Algebra F K] (d : Derivation F K K)
    (hc : ∀ x, d x = 0 → ∃ c : F, algebraMap F K c = x) (S : Subring K) (θ : K) (hθ : θ ≠ 0)
    (hst : ∀ a ∈ S, d a / θ ∈ S) (hden : ∀ x : K, ∃ t ∈ S, t ≠ 0 ∧ t * x ∈ S) :
    ∀ (N : ℕ) (h : Fin N → K), LinearIndependent F h → ∃ s ∈ S, s ≠ 0 ∧
      ∀ a : Fin N → F, ∑ j, a j • h j ∈ S → ∀ j, s * algebraMap F K (a j) ∈ S := by
  intro N
  induction N with
  | zero => exact fun h _ => ⟨1, S.one_mem, one_ne_zero, fun a _ j => j.elim0⟩
  | succ N ih =>
    intro h hli
    set g := h (Fin.last N) with hg
    have hg0 : g ≠ 0 := hli.ne_zero _
    choose u hu hu0 h_loc_16036 using fun j => hden (h j)
    set T := ∏ j, u j with hT
    have hTS : T ∈ S := prod_mem (fun j _ => hu j)
    have adj_101 : T ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => hu0 j)
    have h_loc_2794 : ∀ j, T * h j ∈ S := by
      intro j
      rw [hT, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm (u j), mul_assoc]
      exact S.mul_mem (prod_mem fun i _ => hu i) (h_loc_16036 j)
    let L : K →ₗ[F] K :=
      LinearMap.mulLeft F (g / θ) ∘ₗ d.toLinearMap - LinearMap.mulLeft F (d g / θ)
    have hL : ∀ y, L y = g * (d y / θ) - y * (d g / θ) := by
      intro y
      simp only [L, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        Derivation.coeFn_coe]
      ring
    have h_loc_21703 : L g = 0 := by rw [hL]; ring
    let k : Fin N → K := fun j => T ^ 2 * L (h j.castSucc)
    have hk : ∀ a : Fin N → F, ∑ j, a j • k j = T ^ 2 * L (∑ j, a j • h j.castSucc) := by
      intro a
      simp only [k, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    have h_linIndep_77 : LinearIndependent F k := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      rw [hk] at ha
      have h_lt_325 : L (∑ j, a j • h j.castSucc) = 0 := by
        rcases mul_eq_zero.1 ha with h1 | h1
        · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h1) adj_101
        · exact h1
      set y := ∑ j, a j • h j.castSucc with hy
      have hnum : g * d y - y * d g = 0 := by
        have e : g * d y - y * d g = θ * (g * (d y / θ) - y * (d g / θ)) := by
          field_simp
        rw [e, ← hL, h_lt_325, mul_zero]
      have hdy : d (y / g) = 0 := by
        rw [Derivation.leibniz_div]
        simp only [smul_eq_mul]
        rw [hnum, mul_zero]
      obtain ⟨c, hc'⟩ := hc _ hdy
      have hyc : y = algebraMap F K c * g := by
        rw [hc']; field_simp
      have hb := (Fintype.linearIndependent_iff.1 hli)
        (Fin.lastCases (-c) a) (by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
          rw [← hy, ← hg, hyc, neg_smul, Algebra.smul_def, add_neg_cancel])
      intro j
      simpa using hb j.castSucc
    obtain ⟨s', h_mem_2214, h_ne_zero_1008, hs'⟩ := ih k h_linIndep_77
    refine ⟨s' * (T * g), S.mul_mem h_mem_2214 (h_loc_2794 _), mul_ne_zero h_ne_zero_1008 (mul_ne_zero adj_101 hg0), ?_⟩
    intro a ha
    set f := ∑ j, a j • h j with hf
    have hsplit : f = ∑ j : Fin N, a j.castSucc • h j.castSucc + a (Fin.last N) • g :=
      Fin.sum_univ_castSucc _
    have h_mem_802 : ∑ j, (a ∘ Fin.castSucc) j • k j ∈ S := by
      rw [hk]
      have e1 : L (∑ j : Fin N, (a ∘ Fin.castSucc) j • h j.castSucc) = L f := by
        rw [hsplit, map_add, map_smul, h_loc_21703, smul_zero, add_zero]
        rfl
      rw [e1, hL]
      have key : T ^ 2 * (g * (d f / θ) - f * (d g / θ)) =
          T * (T * g) * (d f / θ) - f * (T * (d (T * g) / θ) - (T * g) * (d T / θ)) := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        ring
      rw [key]
      exact sub_mem (S.mul_mem (S.mul_mem hTS (h_loc_2794 _)) (hst _ ha))
        (S.mul_mem ha (sub_mem (S.mul_mem hTS (hst _ (h_loc_2794 _))) (S.mul_mem (h_loc_2794 _) (hst _ hTS))))
    have h_mem_563 := hs' (a ∘ Fin.castSucc) h_mem_802
    intro j
    induction j using Fin.lastCases with
    | last =>
      have e2 : s' * (T * f) - ∑ i : Fin N, (s' * algebraMap F K (a i.castSucc)) *
          (T * h i.castSucc) = s' * (T * g) * algebraMap F K (a (Fin.last N)) := by
        rw [hsplit, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        have spe_100 : ∀ i : Fin N, s' * (T * (a i.castSucc • h i.castSucc)) =
            (s' * algebraMap F K (a i.castSucc)) * (T * h i.castSucc) := fun i => by
          rw [Algebra.smul_def]; ring
        simp only [spe_100]
        rw [Algebra.smul_def]
        ring
      rw [← e2]
      exact sub_mem (S.mul_mem h_mem_2214 (S.mul_mem hTS ha))
        (sum_mem fun i _ => S.mul_mem (h_mem_563 i) (h_loc_2794 _))
    | cast i =>
      have finite_prime_condition_of_max_valuation_diff : s' * (T * g) * algebraMap F K (a i.castSucc) =
          (s' * algebraMap F K (a i.castSucc)) * (T * g) := by ring
      rw [finite_prime_condition_of_max_valuation_diff]
      exact S.mul_mem (h_mem_563 i) (h_loc_2794 _)

end int_105

theorem int_105 : extension_condition_of_finite_place_and_integral := by
  intro exists_map_of_projective_relations hdisc F K _ _ _ _ hK O d hO hd B θ hP hW N h hli
  obtain ⟨W, h_analytic_53, h_mem_1894⟩ := hW
  have hc := int_105.const exists_map_of_projective_relations hK d hd
  have hden : ∀ x : K, ∃ t ∈ B.toSubring, t ≠ 0 ∧ t * x ∈ B.toSubring := by
    intro x
    have := hP.exists_valuation_extension_adjoin
    obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors B) x
    have e : x * ((q : B) : K) = (p : K) := hpq
    refine ⟨((q : B) : K), (q : B).2, fun h0 => nonZeroDivisors.coe_ne_zero q (Subtype.ext h0), ?_⟩
    rw [mul_comm, e]
    exact p.2
  obtain ⟨s, hsB, hs0, hs⟩ :=
    int_105.exists_common_field_of_same_relations d hc B.toSubring θ hP.ne hP.der_100 hden N h hli
  have : IsNoetherianRing O := by
    have := (hdisc F O hO).1
    infer_instance
  have : Algebra.FiniteType O B := hP.fin
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  obtain ⟨y, hy⟩ : ∃ y : F, y ∉ O := by
    by_contra hcon
    push Not at hcon
    exact hO (ValuationSubring.ext _ _ fun x =>
      ⟨fun _ => ValuationSubring.mem_top x, fun _ => hcon x⟩)
  have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ O.zero_mem)
  have hlo_123 : algebraMap F K y ≠ 0 := (map_ne_zero _).2 hy0
  have hyi : y⁻¹ ∈ O := (O.mem_or_inv_mem y).resolve_left hy
  have h_loc_10103 : ∀ r : O, ((algebraMap O B r : B) : K) = algebraMap F K (r : F) := fun r => rfl
  set h_mem_1595 : B := algebraMap O B ⟨y⁻¹, hyi⟩ with h_arg_9543
  have hxB : (h_mem_1595 : K) = algebraMap F K y⁻¹ := h_loc_10103 _
  have hI : Ideal.span {h_mem_1595} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    rintro ⟨u, hu⟩
    apply hy
    rw [← h_analytic_53 y]
    have h1 : ((u : B) : K) * (((u⁻¹ : Bˣ) : B) : K) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
    rw [hu, hxB, map_inv₀] at h1
    rw [(inv_mul_eq_one₀ (inv_ne_zero hlo_123 |> fun h => by simpa using h)).1 h1]
    exact h_mem_1894 ((u⁻¹ : Bˣ) : B).2
  have hK0 := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {h_mem_1595}) hI
  obtain ⟨m, hm⟩ : ∃ m, (⟨s, hsB⟩ : B) ∉ Ideal.span {h_mem_1595} ^ m := by
    by_contra hcon
    push Not at hcon
    have hmem : (⟨s, hsB⟩ : B) ∈ ⨅ i, Ideal.span {h_mem_1595} ^ i := Submodule.mem_iInf _ |>.2 hcon
    rw [hK0, Ideal.mem_bot] at hmem
    exact hs0 (congrArg Subtype.val hmem)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hm
  refine ⟨y⁻¹ ^ m, pow_ne_zero _ (inv_ne_zero hy0), ?_⟩
  intro a ha j
  by_contra hj
  have hinv : (y⁻¹ ^ m * a j)⁻¹ ∈ O := (O.mem_or_inv_mem _).resolve_left hj
  have h_ne_zero_991 : a j ≠ 0 := by
    rintro h0
    apply hj
    rw [h0, mul_zero]
    exact O.zero_mem
  have h_ne_zero_56 : algebraMap F K (a j) ≠ 0 := (map_ne_zero _).2 h_ne_zero_991
  apply hm
  refine ⟨⟨s * algebraMap F K (a j), hs a ha j⟩ * algebraMap O B ⟨_, hinv⟩, ?_⟩
  apply Subtype.ext
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hxB, h_loc_10103]
  simp only [map_inv₀, map_mul, map_pow]
  field_simp

end w_arith.ValuedFieldExtensions_5.Scheme
