import P.FinsumOverFiberEqBaseAddIte_M39044

noncomputable section
namespace w_arith.RelativeForm_1
open NumberField IsDedekindDomain Module

namespace fiber_sum_absolute_value_condition

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable (K) in
def contract_prime (w : FinitePlace L) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w.maximalIdeal.asIdeal.under (𝓞 K)
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot

variable (K) in
def place_of_absolute_value (w : FinitePlace L) : FinitePlace K := FinitePlace.mk (contract_prime K w)

variable (K) in
def finite_place_index_1 (w : FinitePlace L) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)

instance maximal_ideal_lies_over_contract (w : FinitePlace L) :
    w.maximalIdeal.asIdeal.LiesOver (contract_prime K w).asIdeal := ⟨rfl⟩

theorem finite_place_exponent_pos (w : FinitePlace L) : 0 < finite_place_index_1 K w :=
  Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))

theorem finite_place_algebra_map (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) = place_of_absolute_value K w x ^ finite_place_index_1 K w := by
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (contract_prime K w) w.maximalIdeal x
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
    ← FinitePlace.mk_apply, ← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem restrict_place_eq_iff_ideal_under (w : FinitePlace L) (v : FinitePlace K) :
    place_of_absolute_value K w = v ↔ w.maximalIdeal.asIdeal.under (𝓞 K) = v.maximalIdeal.asIdeal := by
  constructor
  · rintro rfl
    rw [place_of_absolute_value, FinitePlace.maximalIdeal_mk]
    rfl
  · intro h
    rw [← FinitePlace.mk_maximalIdeal v]
    unfold place_of_absolute_value
    congr 1
    ext1
    exact h

theorem primes_over_correspondence (v : FinitePlace K) :
    Set.BijOn (fun w : FinitePlace L => w.maximalIdeal.asIdeal) {w | place_of_absolute_value K w = v}
      (IsDedekindDomain.primesOverFinset v.maximalIdeal.asIdeal (𝓞 L) : Set (Ideal (𝓞 L))) := by
  have hp0 : v.maximalIdeal.asIdeal ≠ ⊥ := v.maximalIdeal.ne_bot
  have : v.maximalIdeal.asIdeal.IsMaximal := v.maximalIdeal.isMaximal
  refine ⟨fun w hw => ?_, fun w₁ _ w₂ _ h => ?_, fun P hP => ?_⟩
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0]
    exact ⟨w.maximalIdeal.isPrime, ⟨((restrict_place_eq_iff_ideal_under w v).1 hw).symm⟩⟩
  · exact FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h)
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0] at hP
    obtain ⟨hPp, hPl⟩ := hP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    refine ⟨FinitePlace.mk ⟨P, hPp, hP0⟩, ?_, ?_⟩
    · change place_of_absolute_value K _ = v
      rw [restrict_place_eq_iff_ideal_under, FinitePlace.maximalIdeal_mk]
      exact hPl.over.symm
    · simp only [FinitePlace.maximalIdeal_mk]

theorem finite_set_of_finite_places_above (v : FinitePlace K) : {w : FinitePlace L | place_of_absolute_value K w = v}.Finite :=
  Set.Finite.of_finite_image ((Finset.finite_toSet _).subset (primes_over_correspondence v).mapsTo.image_subset)
    (primes_over_correspondence v).injOn

theorem sum_finite_place_exponents (v : FinitePlace K) :
    ∑ w ∈ (finite_set_of_finite_places_above (L := L) v).toFinset, finite_place_index_1 K w = finrank K L := by
  set p := v.maximalIdeal.asIdeal with hp
  have hp0 : p ≠ ⊥ := v.maximalIdeal.ne_bot
  have : p.IsMaximal := v.maximalIdeal.isMaximal
  have hsum : ∑ P ∈ IsDedekindDomain.primesOverFinset p (𝓞 L),
      P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) = finrank K L := by
    rw [Finset.sum_subtype _ (fun P => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 L)),
      Ideal.sum_ramification_inertia_eq_finrank, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  rw [← finsum_mem_eq_finite_toFinset_sum,
    finsum_mem_eq_of_bijOn (f := finite_place_index_1 K) (g := fun P : Ideal (𝓞 L) => P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K)) _
      (primes_over_correspondence v) (fun _ _ => rfl), finsum_mem_coe_finset, hsum]

omit [NumberField K] [NumberField L] in
theorem comap_eq_iff_lies_over (w : InfinitePlace L) (v : InfinitePlace K) :
    w.comap (algebraMap K L) = v ↔ w.LiesOver v := by
  constructor
  · rintro rfl
    exact ⟨by ext; rfl⟩
  · intro h
    exact InfinitePlace.LiesOver.comap_eq w v

theorem finsum_const_eq_ncard_mul {α : Type} [Finite α] (s : Set α) (c : ℝ) : ∑ᶠ w ∈ s, c = s.ncard * c := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ s.toFinite, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card s s.toFinite]

theorem finsum_mult_over (v : InfinitePlace K) :
    ∑ᶠ (w : InfinitePlace L) (_ : w.comap (algebraMap K L) = v), (w.mult : ℝ) = finrank K L * v.mult := by
  have hs : {w : InfinitePlace L | w.comap (algebraMap K L) = v} =
      InfinitePlace.ramifiedPlacesOver L v ∪ InfinitePlace.unramifiedPlacesOver L v := by
    rw [InfinitePlace.union_ramifiedPlacesOver_unramifiedPlacesOver]
    ext w
    exact comap_eq_iff_lies_over w v
  have h_loc_2301 : ∀ w ∈ InfinitePlace.ramifiedPlacesOver L v, (w.mult : ℝ) = 2 := by
    intro w hw
    rw [InfinitePlace.IsComplex.mult_eq_two (InfinitePlace.isRamified_iff.1 hw.2).1]
    norm_num
  have hunr : ∀ w ∈ InfinitePlace.unramifiedPlacesOver L v, (w.mult : ℝ) = v.mult := by
    intro w hw
    have := hw.1
    rw [← hw.2.eq, InfinitePlace.LiesOver.comap_eq w v]
  have key := InfinitePlace.unramifedPlacesOver_ncard_add_eq_finrank L v
  change ∑ᶠ w ∈ {w : InfinitePlace L | w.comap (algebraMap K L) = v}, (w.mult : ℝ) = _
  rw [hs, finsum_mem_union (InfinitePlace.disjoint_ramifiedPlacesOver_unramifiedPlacesOver L v)
      (Set.toFinite _) (Set.toFinite _), finsum_mem_congr rfl h_loc_2301, finsum_mem_congr rfl hunr,
    finsum_const_eq_ncard_mul, finsum_const_eq_ncard_mul]
  rcases v.isReal_or_isComplex with wed_100 | wed_100
  · have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard +
        2 * (InfinitePlace.ramifiedPlacesOver L v).ncard := by
      rw [← key]; push_cast; ring
    rw [wed_100.mult_eq_one, hk]
    push_cast
    ring
  · have h0 : InfinitePlace.ramifiedPlacesOver L v = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w hw => ?_
      have := hw.1
      exact InfinitePlace.not_isReal_iff_isComplex.2 wed_100
        (InfinitePlace.IsRamified.liesOver_isReal_under w v hw.2)
    have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard := by
      rw [← key, h0]; simp
    rw [h0, wed_100.mult_eq_two, hk]
    simp

theorem sum_mult_comap (f : InfinitePlace K → ℝ) :
    ∑ W : InfinitePlace L, (W.mult : ℝ) * f (W.comap (algebraMap K L)) =
      finrank K L * ∑ w : InfinitePlace K, (w.mult : ℝ) * f w := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun W : InfinitePlace L => W.comap (algebraMap K L)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc : ∀ W ∈ Finset.univ.filter (fun W : InfinitePlace L => W.comap (algebraMap K L) = w),
      (W.mult : ℝ) * f (W.comap (algebraMap K L)) = W.mult * f w := fun W hW => by
    rw [(Finset.mem_filter.mp hW).2]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_mul,
    ← finsum_cond_eq_sum_of_cond_iff (fun W : InfinitePlace L => (W.mult : ℝ))
      (p := fun W => W.comap (algebraMap K L) = w) (fun _ => by simp), finsum_mult_over]
  ring

end fiber_sum_absolute_value_condition

open fiber_sum_absolute_value_condition in
theorem number_field_absolute_value_condition_holds_1 : fiber_sum_absolute_value_condition := by
  intro K L _ _ _ _ ι
  let _ : Algebra K L := ι.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ L) q, eq_ratCast (algebraMap ℚ K) q, map_ratCast]
  have h_loc_3154 : finrank ℚ K * finrank K L = finrank ℚ L := finrank_mul_finrank ℚ K L
  refine ⟨⟨place_of_absolute_value K, finite_place_index_1 K, fun W => ⟨finite_place_exponent_pos W, finite_place_algebra_map W⟩, fun w => ?_⟩, fun f => ?_⟩
  · classical
    refine ⟨(finite_set_of_finite_places_above (L := L) w).toFinset, fun W => Set.Finite.mem_toFinset _, ?_⟩
    rw [sum_finite_place_exponents, h_loc_3154]
  · change (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, (W.mult : ℝ) * f (W.comap (algebraMap K L)) = _
    rw [sum_mult_comap, ← mul_assoc, ← Nat.cast_mul, h_loc_3154]

end w_arith.RelativeForm_1
