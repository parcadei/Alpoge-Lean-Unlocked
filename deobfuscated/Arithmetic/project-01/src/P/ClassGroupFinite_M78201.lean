module
public import P.EquivariantVectorCovectorFamily_M40813

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1

open NumberField IsDedekindDomain

namespace has_finite_class_group

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def exterior_differential_map_1 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def exterior_differential_map : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (exterior_differential_map_1 L K L' K')

private lemma map_exterior_differentials (v : Fin g → Ω[K⁄L]) :
    exterior_differential_map L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [exterior_differential_map, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma differential_map_scaling (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    exterior_differential_map L K L' K' (k • x) = algebraMap K K' k • exterior_differential_map L K L' K' x := by
  rw [map_smul, algebraMap_smul]

end Transport

private lemma exists_nonzero_integral_multiple_of_algebraic {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {x : K} (hx : IsAlgebraic L x) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem
      (algebraMap L K (algebraMap (𝓞 L) L d) * x) := by
  let _ : Algebra (𝓞 L) K := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).toAlgebra
  have : IsScalarTower (𝓞 L) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨d, hd⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors (𝓞 L)) x
      hx.isIntegral
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hint
  exact hint

private lemma integral_denominator_set_transfer {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (S : Subring K)
    (hO : ∀ d : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L d) ∈ S) {s : Set K}
    (hs : ∀ x ∈ s, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S)
    {x : K} (hx : x ∈ Algebra.adjoin L s) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) r
    have hq' : algebraMap (𝓞 L) L q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    refine ⟨q, nonZeroDivisors.ne_zero hq, ?_⟩
    rw [← map_mul, mul_div_cancel₀ _ hq']
    exact hO p
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x + y) =
        algebraMap L K (algebraMap (𝓞 L) L d₂) * (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) +
          algebraMap L K (algebraMap (𝓞 L) L d₁) *
            (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem (hO d₂) m₁) (mul_mem (hO d₁) m₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x * y) =
        (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) *
          (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact mul_mem m₁ m₂

private lemma mem_of_integral_over_integers {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : ValuationSubring K) (hO : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) {x : K}
    (hx : ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem x) : x ∈ O := by
  let φ : 𝓞 L →+* O := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).codRestrict O.toSubring hO
  obtain ⟨p, hp, hpx⟩ := hx
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

private lemma valuation_cover_of_affine_model {L K ι : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AffineFunctionFieldModel L K g) (c : L) (hc : c ≠ 0) (S : ι → Subring K)
    (hcover : ∀ O : ValuationSubring K, (∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) →
      ∃ k, S k ≤ O.toSubring)
    (hlo_136 : ∀ k, RegularOn_1 L (S k : Set K) (algebraMap L K c • m.base_change_volume_form L K)) :
    affine_function_field_model_condition_1 m := by
  refine ⟨L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb
  obtain ⟨hsq, -, -⟩ := hb
  have h_le_1978 : ∀ x : L, algebraMap K K' (algebraMap L K x) = algebraMap L' K' (b x) :=
    fun x => RingHom.congr_fun hsq x
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => h_le_1978 x
  refine ⟨b c, ?_, (map_ne_zero b).2 hc⟩
  simp only [smoothMultipliers_1, Set.mem_setOf_eq]
  intro O hO hR
  let V : ValuationSubring K' := { O.toSubring with mem_or_inv_mem' := hO.1 }
  have hV : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ V.comap (algebraMap K K') := by
    intro a
    rw [ValuationSubring.mem_comap, h_le_1978]
    exact hR (RingOfIntegers.mapRingHom b a)
  obtain ⟨k, hk⟩ := hcover _ hV
  obtain ⟨N, a, f, haf, hω⟩ := hlo_136 k
  have h1 : exterior_differential_map L K L' K' (m.base_change_volume_form L K) = m.base_change_volume_form L' K' := by
    rw [AffineFunctionFieldModel.base_change_volume_form, AffineFunctionFieldModel.base_change_volume_form, differential_map_scaling, map_exterior_differentials]
    simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
  have h2 := congrArg (exterior_differential_map L K L' K') hω
  rw [differential_map_scaling, h1, map_sum, h_le_1978] at h2
  unfold RegularOn_1
  refine ⟨N, fun j => algebraMap K K' (a j), fun j i => algebraMap K K' (f j i),
    fun j => ⟨?_, fun i => ?_⟩, ?_⟩
  · exact ValuationSubring.mem_comap.1 (hk (haf j).1)
  · exact ValuationSubring.mem_comap.1 (hk ((haf j).2 i))
  · rw [h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [differential_map_scaling, map_exterior_differentials]
    simp only [KaehlerDifferential.map_D]

private lemma evaluation_field_cover {M : ℕ} (hM : 0 < M) {L F : Type} [Field L] [NumberField L] [Field F]
    [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g)
    (hcov : ∀ O : ValuationSubring (evaluation_field hM ρ), ∃ b, ∀ c,
      evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b ∈ O)
    (hlo_136 : ∀ b, ∃ (n : ℕ) (a : Fin n → evaluation_field hM ρ)
      (I : Fin n → Fin g → Der_100 g M), (∀ j, a j ∈ affine_chart_to_sections hM ρ b) ∧
        m.base_change_volume_form L (evaluation_field hM ρ) = ∑ j, a j • top_differential_form_1 hM ρ b (I j)) :
    affine_function_field_model_condition_1 m := by
  choose n a I ha complex_function_pairing using hlo_136
  have hsub : ∀ b, (Set.range fun c => evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b) ⊆
      (evaluation_subring hM ρ b : Set (evaluation_field hM ρ)) :=
    fun b => Set.subset_union_right.trans Subring.subset_closure
  have hint : ∀ b (d : 𝓞 L), algebraMap L (evaluation_field hM ρ) (algebraMap (𝓞 L) L d) ∈
      evaluation_subring hM ρ b :=
    fun b d => Subring.subset_closure (Or.inl (RingHom.isIntegralElem_map _))
  have hgen : ∀ b, ∀ x ∈ ({k | IsAlgebraic L k} ∪
      Set.range fun c => evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b),
      ∃ d : 𝓞 L, d ≠ 0 ∧
        algebraMap L (evaluation_field hM ρ) (algebraMap (𝓞 L) L d) * x ∈
          evaluation_subring hM ρ b := by
    rintro b x (hx | hx)
    · obtain ⟨d, hd, hdx⟩ := exists_nonzero_integral_multiple_of_algebraic hx
      exact ⟨d, hd, Subring.subset_closure (Or.inl hdx)⟩
    · exact ⟨1, one_ne_zero, by simpa using hsub b hx⟩
  choose d has_matrix_derivative_at_ratio hdmem using fun p : (Σ b, Fin (n b)) =>
    integral_denominator_set_transfer (evaluation_subring hM ρ p.1) (hint p.1) (hgen p.1)
      (ha p.1 p.2)
  have hD : algebraMap (𝓞 L) L (∏ p, d p) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2
      (Finset.prod_ne_zero_iff.2 fun p _ => has_matrix_derivative_at_ratio p)
  have h_loc_21159 : ∀ b j, algebraMap L (evaluation_field hM ρ) (algebraMap (𝓞 L) L (∏ p, d p)) *
      a b j ∈ evaluation_subring hM ρ b := by
    intro b j
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ ⟨b, j⟩), map_mul, map_mul,
      mul_comm (algebraMap L _ (algebraMap (𝓞 L) L (d ⟨b, j⟩))), mul_assoc]
    exact mul_mem (hint b _) (hdmem ⟨b, j⟩)
  refine valuation_cover_of_affine_model m _ hD (evaluation_subring hM ρ) ?_ ?_
  · intro O hO
    obtain ⟨b, hb⟩ := hcov O
    refine ⟨b, Subring.closure_le.2 (Set.union_subset (fun x hx => mem_of_integral_over_integers O hO hx) ?_)⟩
    rintro _ ⟨c, rfl⟩
    exact hb c
  · intro b
    unfold RegularOn_1
    refine ⟨n b, fun j => algebraMap L _ (algebraMap (𝓞 L) L (∏ p, d p)) * a b j,
      fun j k => evaluation_coordinate hM ρ (I b j k) / evaluation_coordinate hM ρ b,
      fun j => ⟨h_loc_21159 b j, fun k => hsub b ⟨I b j k, rfl⟩⟩, ?_⟩
    rw [complex_function_pairing b, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [top_differential_form_1, smul_smul]

end has_finite_class_group

open has_finite_class_group in
public theorem class_group_finite : has_finite_class_group := by
  unfold has_finite_class_group
  intro h_loc_16887 h_arg_14177 h_loc_21587 h_arg_3922 h_exists_155 h_arg_12538
  unfold number_field_prime_specialization abelian_model_condition
  intro n K _ A hpp S hlo_168 m hm
  obtain ⟨σ, Ω, h_mem_2487, h_loc_18065⟩ := hpp
  obtain ⟨M₀, h_loc_3537, h_loc_725⟩ := h_arg_14177 A.dim
  have hM : 0 < 8 * M₀ := by omega
  have h_loc_9582 : 8 ∣ 8 * M₀ := dvd_mul_right 8 M₀
  obtain ⟨D, -, hL⟩ := h_loc_21587 (8 * M₀) hM h_loc_9582 A.dim (Module.finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, -, -, hi, hy, -, h_loc_13670, -⟩ := hL K A σ Ω S rfl rfl h_mem_2487 h_loc_18065 hlo_168
  obtain ⟨F, _, _, ρ, φ, hcone, hcomp⟩ :=
    h_arg_3922 (8 * M₀) hM h_loc_9582 K A σ Ω h_mem_2487 h_loc_18065 L j i y hi hy h_loc_13670
  obtain ⟨m', h_loc_18213, hcoeff, h_loc_1904⟩ :=
    h_exists_155 A.dim K L A.coordinate_field_of_two_families (evaluation_field hM ρ) φ hcomp m
  refine (h_arg_12538 A.dim K L A.coordinate_field_of_two_families (evaluation_field hM ρ) φ m m' hcomp h_loc_18213 hcoeff
    h_loc_1904).1.1 ?_
  have hm' : m'.Regular_1 := by
    intro s
    rw [h_loc_1904 s]
    exact hm _
  exact evaluation_field_cover hM ρ m' (h_loc_16887 A.dim (8 * M₀) hM Ω h_mem_2487 L i F ρ hcone)
    (h_loc_725 (8 * M₀) hM (dvd_mul_left M₀ 8) Ω h_mem_2487 L i y hy F ρ hcone m' hm')

end w_arith.AbelianHeights_1.Neron_1
