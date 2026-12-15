module
public import P.UniformBoxBounds_M87300

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
open Filter MvPolynomial

theorem relative_height_condition_holds : relative_height_condition_1 := by
  intro wed_100 U J F _ _ 𝔸 K _ ι G
  obtain ⟨hq, -, -, -, -, -, exists_mvpolynomial_of_bivariate, -⟩ := wed_100 U J F 𝔸
  let f : MvPolynomial G ℤ →+* K := (aeval fun g : G => (g : K)).toRingHom
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (RingHom.ker f)
  have h0 : ∀ᶠ i in U, 𝔸.val i 0 = 0 := by simpa using hq 0
  have hS' : ∀ᶠ i in U, ∀ p ∈ S, aeval (fun g : G => 𝔸.val i (ι g)) p = 0 := by
    rw [eventually_all_finset]
    intro p hp
    filter_upwards [exists_mvpolynomial_of_bivariate G (fun g => ι g) p, h0] with i hi mul_vec_mem_kernel
    have hp' : f p = 0 := by
      rw [← RingHom.mem_ker, ← hS]
      exact Submodule.subset_span hp
    have hc : aeval (fun g : G => ι (g : K)) p = ι (f p) :=
      (comp_aeval_apply (fun g : G => (g : K)) ι.toIntAlgHom p).symm
    rw [← hi, hc, hp', map_zero, mul_vec_mem_kernel]
  filter_upwards [hS'] with i hi
  let e : MvPolynomial G ℤ →+* F i := (aeval fun g : G => 𝔸.val i (ι g)).toRingHom
  have hk : RingHom.ker f.rangeRestrict ≤ RingHom.ker e := by
    rw [RingHom.ker_rangeRestrict, ← hS]
    exact Submodule.span_le.2 fun p hp => hi p hp
  refine ⟨⟨f.range, f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨e, hk⟩⟩, ?_⟩
  intro g hg
  have hX : f (X ⟨g, hg⟩) = g := by simp [f]
  have hmem : g ∈ f.range := ⟨X ⟨g, hg⟩, hX⟩
  refine ⟨hmem, ?_⟩
  have hsub : (⟨g, hmem⟩ : f.range) = f.rangeRestrict (X ⟨g, hg⟩) := Subtype.ext hX.symm
  simp only [FieldValuedPoint.val, hmem, ↓reduceDIte]
  rw [hsub, RingHom.liftOfSurjective_comp_apply]
  simp [e]

end w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
