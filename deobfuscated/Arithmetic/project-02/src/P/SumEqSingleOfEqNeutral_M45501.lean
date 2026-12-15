import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace is_admissible_prime_weight

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem uniform_extension_mono {p q : AbsoluteValueExtensionPoint L t → Prop} (hp : uniform_extension_property p) (h : ∀ b, p b → q b) : uniform_extension_property q := by
  obtain ⟨a, ha, hp⟩ := hp
  exact ⟨a, ha, fun b hb => h b (hp b hb)⟩

theorem uniform_extension_finset_forall (hM : ValuationActionHypotheses L t) {ι : Type} (s : Finset ι) (p : ι → AbsoluteValueExtensionPoint L t → Prop)
    (hp : ∀ i, uniform_extension_property (p i)) : uniform_extension_property fun b => ∀ i ∈ s, p i b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s _ ih =>
    refine uniform_extension_mono (hM.both _ _ (hp j) ih) fun b hb i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hb.1
    · exact hb.2 i hi

theorem sum_eq_single_of_eq_neutral {r : ℕ} (a : Fin r → Ω) : ∑ i, a i • (Pi.single i 1 : Fin r → Ω) = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem valuation_dot_product_le_one {r : ℕ} (b : Valuation Ω ℝ≥0) (κ v : Fin r → Ω) (hκ : ∀ i, b (κ i) ≤ 1)
    (wed_100 : ∀ i, b (v i) ≤ 1) : b (κ ⬝ᵥ v) ≤ 1 := by
  unfold dotProduct
  refine b.map_sum_le fun i _ => ?_
  rw [map_mul]
  exact mul_le_one' (hκ i) (wed_100 i)

end is_admissible_prime_weight

open is_admissible_prime_weight in
theorem valuation_tower_criterion_1 : valuation_dimension_condition := by
  intro k L Ω _ _ _ t hB r ν hν κ hκ
  have hM := k.valuation_group_data.mean L Ω t hB
  have hD := k.valuation_group_data.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  set e : Fin r → Fin r → Ω := fun i => Pi.single i 1 with he
  have hbe : (⇑(Pi.basisFun Ω (Fin r)) : Fin r → Fin r → Ω) = e := funext fun i => Pi.basisFun_apply Ω (Fin r) i
  have hlo_136 : Submodule.span Ω (Set.range e) = ⊤ := hbe ▸ (Pi.basisFun Ω (Fin r)).span_eq
  have hli : LinearIndependent Ω e := hbe ▸ (Pi.basisFun Ω (Fin r)).linearIndependent
  obtain ⟨-, -, ⟨N, hN⟩, h_loc_1051⟩ := hD.basis ν r e (hlo_136 ▸ hν) hli
  obtain ⟨N', hNN', h_arg_2053, -⟩ := hM.level N (Finset.univ.image κ)
  have exc_101 : t ≠ 0 := fun h => hB.trans (h ▸ isAlgebraic_zero)
  have hA : uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => valued_family_condition b.1 (ν b) e ∧ b.1 t = 1 ∧ ∀ i ∈ Finset.univ, b.1 (κ i) ≤ 1 := by
    refine hM.both _ _ h_loc_1051 (hM.both _ _ ⟨t, exc_101, fun b hb => hb⟩ (uniform_extension_finset_forall hM _ _ fun i => ?_))
    by_cases hi : κ i = 0
    · exact ⟨1, one_ne_zero, fun b _ => by simp [hi]⟩
    · exact ⟨κ i, hi, fun b hb => hb.le⟩
  obtain ⟨s, hs⟩ := hM.finite N' _ hA
  choose c hc using hκ
  refine ⟨insert 0 (s.image c), fun b => ?_⟩
  rcases hs b with ⟨hon, ht, hk⟩ | ⟨b', hb', h_loc_19963⟩
  · refine ⟨0, Finset.mem_insert_self _ _, fun v wed_100 => ?_⟩
    have hv' : ∀ i, b.1 (v i) ≤ 1 := by
      rw [← sum_eq_single_of_eq_neutral v, hon v] at wed_100
      exact fun i => Finset.sup_le_iff.1 wed_100 i (Finset.mem_univ i)
    rw [map_zero, sub_zero, map_mul, ht, mul_one]
    exact valuation_dot_product_le_one b.1 κ v (fun i => hk i (Finset.mem_univ i)) hv'
  · refine ⟨c b', Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb'), fun v wed_100 => ?_⟩
    obtain ⟨γ, hγ⟩ := hM.conj N' b' b fun a ha => (h_loc_19963 a ha).symm
    have hfix : ∀ x ∈ N'.1, γ x = x := fun x hx => γ.commutes ⟨x, hx⟩
    let γ₀ : Ω ≃ₐ[N.1] Ω := { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, hNN' x.2⟩ }
    have hR := hN γ₀ b' b hγ v
    rw [sum_eq_single_of_eq_neutral] at hR
    have h_loc_15973 : ν b' (fun i => γ (v i)) ≤ 1 := by
      have : (∑ i, γ₀ (v i) • e i) = fun i => γ (v i) := sum_eq_single_of_eq_neutral (fun i => γ (v i))
      rw [← this, ← hR]
      exact wed_100
    have key := hc b' (fun i => γ (v i)) h_loc_15973
    have h_loc_4764 : t ∈ N'.1 := by
      simpa using N'.1.algebraMap_mem (⟨t, mem_adjoin_simple_self L t⟩ : L⟮t⟯)
    have hle_103 : algebraMap L Ω (c b') ∈ N'.1 := by
      have := N'.1.algebraMap_mem (algebraMap L L⟮t⟯ (c b'))
      rwa [← IsScalarTower.algebraMap_apply] at this
    rw [hγ, map_mul, map_sub, hfix t h_loc_4764, hfix _ hle_103]
    convert key using 3
    unfold dotProduct
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hfix _ (h_arg_2053 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
