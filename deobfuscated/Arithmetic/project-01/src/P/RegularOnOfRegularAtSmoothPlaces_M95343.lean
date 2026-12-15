module
public import P.IntegralityOverSet_M07734
public import P.NumberFieldSubmoduleProperty_M24063
public import P.NumberFieldExtensionBound_M81498
public import P.IntegrallyClosedOfEtale_M84169
public import P.QuotientMemColonIff_M93585

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.dedekind_number_field_condition_57

open NumberField Module KaehlerDifferential

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem exists_subring_smul_wedge (O : Subring K) (t : Fin g → K) (v : Fin g → Ω[K⁄L])
    (wed_100 : ∀ i, ∃ c : Fin g → K, (∀ j, c j ∈ O) ∧ v i = ∑ j, c j • D L K (t j)) :
    ∃ h ∈ O, exteriorPower.ιMulti K g v = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
  choose c h_mem_1318 hc using wed_100
  set η := exteriorPower.ιMulti K g (fun i => D L K (t i))
  have hvc : v = fun i => ∑ j, c i j • D L K (t j) := funext hc
  have hs : exteriorPower.ιMulti K g (fun i => ∑ j, c i j • D L K (t j)) =
      ∑ r : Fin g → Fin g, exteriorPower.ιMulti K g (fun i => c i (r i) • D L K (t (r i))) :=
    (exteriorPower.ιMulti K g).toMultilinearMap.map_sum (fun i j => c i j • D L K (t j))
  rw [hvc, hs]
  refine Finset.sum_induction _ (fun x => ∃ h ∈ O, x = h • η) ?_ ⟨0, O.zero_mem, by simp⟩ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, O.add_mem ha hb, by rw [add_smul]⟩
  · intro σ _
    have eval2_smul_of_is_homogeneous : exteriorPower.ιMulti K g (fun i => c i (σ i) • D L K (t (σ i))) =
        (∏ i, c i (σ i)) • exteriorPower.ιMulti K g (fun i => D L K (t (σ i))) :=
      (exteriorPower.ιMulti K g).toMultilinearMap.map_smul_univ (fun i => c i (σ i)) (fun i => D L K (t (σ i)))
    rw [eval2_smul_of_is_homogeneous]
    have height_bound_prod : ∏ i, c i (σ i) ∈ O := O.prod_mem fun i _ => h_mem_1318 i (σ i)
    by_cases hσ : Function.Injective σ
    · let e : Equiv.Perm (Fin g) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
      have h_le_562 := (exteriorPower.ιMulti K g).map_perm (fun i => D L K (t i)) e
      have he : (fun i => D L K (t (σ i))) = (fun i => D L K (t i)) ∘ e := rfl
      refine ⟨(∏ i, c i (σ i)) * ((Equiv.Perm.sign e : ℤ) : K), O.mul_mem height_bound_prod (intCast_mem O _), ?_⟩
      rw [he, h_le_562, mul_smul, Units.smul_def, Int.cast_smul_eq_zsmul K]
    · refine ⟨0, O.zero_mem, ?_⟩
      rw [(exteriorPower.ιMulti K g).map_eq_zero_of_not_injective _ (fun h => hσ fun a b hab =>
        h (congrArg (fun k => D L K (t k)) hab)), smul_zero, zero_smul]

theorem differential_mem_subring_span (O : Subring K) (B : Set K) (h_loc_21923 : B ⊆ O) (hO : integrality_over_set B O) (t : Fin g → K)
    (ht : ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧ D L K b = ∑ i, c i • D L K (t i)) (y : K) (hy : y ∈ O) :
    ∃ c : Fin g → K, (∀ j, c j ∈ O) ∧ D L K y = ∑ j, c j • D L K (t j) := by
  obtain ⟨b, hb, s, hs, hs0, h_loc_7349, rfl⟩ := hO y hy
  obtain ⟨valuation_det_le_of_span, hcb, h_loc_20842⟩ := ht b hb
  obtain ⟨cs, hcs, hDs⟩ := ht s hs
  have hinv : D L K s⁻¹ = -(s⁻¹ * s⁻¹) • D L K s := by
    have h1 : D L K (s * s⁻¹) = 0 := by rw [mul_inv_cancel₀ hs0, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz] at h1
    have h2 : s • D L K s⁻¹ = -(s⁻¹ • D L K s) := eq_neg_of_add_eq_zero_left h1
    calc D L K s⁻¹ = s⁻¹ • (s • D L K s⁻¹) := by rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
      _ = _ := by rw [h2, smul_neg, smul_smul, neg_smul]
  refine ⟨fun j => s⁻¹ * valuation_det_le_of_span j + b * (-(s⁻¹ * s⁻¹)) * cs j, fun j => ?_, ?_⟩
  · exact O.add_mem (O.mul_mem h_loc_7349 (h_loc_21923 (hcb j)))
      (O.mul_mem (O.mul_mem (h_loc_21923 hb) (O.neg_mem (O.mul_mem h_loc_7349 h_loc_7349))) (h_loc_21923 (hcs j)))
  · rw [Derivation.leibniz, hinv, h_loc_20842, hDs, smul_smul]
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_smul, ← add_smul]
    congr 1
    ring

theorem regular_form_eq_subring_smul (O : Subring K) (B : Set K) (h_loc_21923 : B ⊆ O) (hO : integrality_over_set B O) (t : Fin g → K)
    (ht : ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧ D L K b = ∑ i, c i • D L K (t i))
    (ω : ⋀[K]^g Ω[K⁄L]) (hω : RegularOn_1 L (O : Set K) ω) :
    ∃ h ∈ O, ω = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
  obtain ⟨n, a, f, hmem, rfl⟩ := hω
  refine Finset.sum_induction _ (fun x => ∃ h ∈ O, x = h • exteriorPower.ιMulti K g (fun i => D L K (t i))) ?_
    ⟨0, O.zero_mem, by simp⟩ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, O.add_mem ha hb, by rw [add_smul]⟩
  · intro j _
    obtain ⟨h, hh, he⟩ := exists_subring_smul_wedge O t _ fun i =>
      differential_mem_subring_span O B h_loc_21923 hO t ht (f j i) ((hmem j).2 i)
    exact ⟨a j * h, O.mul_mem (hmem j).1 hh, by rw [he, mul_smul]⟩

theorem dedekind_condition_of_integral_generator (hD : exists_order_differential_generators) (hF : ess_finite_type_and_smooth_of_integrality) (hN : has_integral_generator)
    (hK : exists_valuation_overring_excluding_element_1) : dedekind_number_field_condition_57 := by
  intro L K _ _ _ _ g B ω hg hB hreg
  obtain ⟨t, h_loc_9423, ht⟩ := hD L K g B hg hB
  have place : ∀ O : Subalgebra (𝓞 L) K, B ≤ O → (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) → integrality_over_set (B : Set K) O →
      ∃ h ∈ O, ω = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
    intro O h_loc_21923 wed_100 hfr
    obtain ⟨h1, h2⟩ := hF L K B O hB h_loc_21923 hfr
    exact regular_form_eq_subring_smul O.toSubring B h_loc_21923 hfr t ht ω (hreg O ⟨wed_100, h1, h2⟩ h_loc_21923)
  have h_loc_19293 := hB.2.1
  have htop : integrality_over_set (B : Set K) (⊤ : Subalgebra (𝓞 L) K) := by
    intro y _
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := B) y
    refine ⟨a, a.2, s, s.2, ?_, Algebra.mem_top, div_eq_mul_inv _ _⟩
    exact fun h0 => nonZeroDivisors.ne_zero hs (Subtype.ext h0)
  obtain ⟨h₀, -, h_ne_zero_1075⟩ := place ⊤ le_top (fun _ => Or.inl (Algebra.mem_top)) htop
  by_cases hη : exteriorPower.ιMulti K g (fun i => D L K (t i)) = 0
  · refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
    rw [h_ne_zero_1075, hη, smul_zero]
    simp
  · have hB₀ : h₀ ∈ B := by
      by_contra hx
      obtain ⟨h_loc_20993, hInt⟩ := hN L K B hB
      obtain ⟨O, h_loc_21923, wed_100, hfr, h_loc_13692⟩ := hK K B.toSubring h_loc_20993 hInt h_loc_19293 h₀ hx
      let O' : Subalgebra (𝓞 L) K := { O with algebraMap_mem' := fun r => h_loc_21923 (B.algebraMap_mem r) }
      obtain ⟨h, hh, hω⟩ := place O' (fun x hx => h_loc_21923 hx) wed_100 hfr
      have : h₀ = h := smul_left_injective K hη (h_ne_zero_1075.symm.trans hω)
      exact h_loc_13692 (by rw [this]; exact hh)
    refine ⟨1, fun _ => h₀, fun _ => t, fun _ => ⟨hB₀, h_loc_9423⟩, ?_⟩
    rw [Fin.sum_univ_one]
    exact h_ne_zero_1075

end w_arith.AbelianHeights_1.Neron_1.dedekind_number_field_condition_57

namespace w_arith.AbelianHeights_1.Neron_1

public theorem regular_on_of_regular_at_smooth_places : dedekind_number_field_condition_57 :=
  dedekind_number_field_condition_57.dedekind_condition_of_integral_generator dedekind_number_field_condition_57.number_field_submodule_property_4 dedekind_number_field_condition_57.number_field_extension_bound_3
    dedekind_number_field_condition_57.exists_integral_generator dedekind_number_field_condition_57.exists_valuation_overring_excluding_element

end w_arith.AbelianHeights_1.Neron_1
