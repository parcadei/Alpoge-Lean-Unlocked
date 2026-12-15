module
public import P.ValuationEqExpNegOfOrderEq_M16539
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.number_ring_condition_3
open NumberField IsDedekindDomain Module FractionalIdeal
open scoped nonZeroDivisors

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

def height_one_prime_over_1 (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) : HeightOneSpectrum (𝓞 L') where
  asIdeal := q.1
  isPrime := q.2.1
  ne_bot := by
    haveI := q.2.2
    exact Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot q.1

def restrict_height_one_prime_1 (w' : HeightOneSpectrum (𝓞 L')) : HeightOneSpectrum (𝓞 L) where
  asIdeal := w'.asIdeal.under (𝓞 L)
  isPrime := inferInstance
  ne_bot := fun h => w'.ne_bot (Ideal.eq_bot_of_under_eq_bot h)

theorem restrict_prime_over (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) :
    restrict_height_one_prime_1 (height_one_prime_over_1 w q) = w := by
  haveI := q.2.2
  exact HeightOneSpectrum.ext (Ideal.LiesOver.over (P := q.1) (p := w.asIdeal)).symm

theorem place_order_algebra_map (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) (c : L) :
    placeOrder_1 (height_one_prime_over_1 w q) (algebraMap L L' c) = (q.1.ramificationIdx (𝓞 L) : ℤ) * placeOrder_1 w c := by
  haveI := q.2.2
  haveI := q.2.1
  haveI : Module.IsTorsionFree (𝓞 L) (𝓞 L') := isTorsionFree_iff_algebraMap_injective.2
    ((RingHom.injective_iff_ker_eq_bot _).2 (RingOfIntegers.ker_algebraMap_eq_bot L L'))
  haveI : (height_one_prime_over_1 w q).asIdeal.LiesOver w.asIdeal := q.2.2
  have h := HeightOneSpectrum.valuation_liesOver L' w (height_one_prime_over_1 w q) c
  unfold placeOrder_1
  rw [← h, WithZero.log_pow, nsmul_eq_mul, show (height_one_prime_over_1 w q).asIdeal = q.1 from rfl,
    Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal q.1 w.ne_bot]
  ring

theorem height_one_prime_over_is_above (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) :
    IsAbovePlace_1 w (height_one_prime_over_1 w q) := by
  haveI := q.2.1
  haveI : Module.Finite (𝓞 L) (𝓞 L') := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 L')
  have he : 0 < (q.1.ramificationIdx (𝓞 L) : ℤ) := by exact_mod_cast Ideal.ramificationIdx_pos q.1 (𝓞 L)
  intro c
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [valuation_subring_lt_one_iff _ ((_root_.map_ne_zero _).2 hc), valuation_subring_lt_one_iff _ hc, place_order_algebra_map]
  constructor
  · intro h
    by_contra h'
    push_neg at h'
    nlinarith
  · intro h
    positivity

theorem abs_norm_prime_over (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) :
    (Ideal.absNorm (height_one_prime_over_1 w q).asIdeal : ℝ) = (Ideal.absNorm w.asIdeal : ℝ) ^ q.1.inertiaDeg (𝓞 L) := by
  haveI := q.2.1
  haveI := q.2.2
  haveI : Module.Finite (𝓞 L) (𝓞 L') := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 L')
  have h := Ideal.absNorm_pow_inertiaDeg (p := w.asIdeal) (q := q.1)
  change (Ideal.absNorm q.1 : ℝ) = _
  rw [← h]
  push_cast
  rfl

theorem log_norm_ideal_product {I : FractionalIdeal (𝓞 L')⁰ L'} (hI : I ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 L')))
    (hT : ∀ v, count L' v I ≠ 0 → v ∈ T) :
    Real.log (absNorm I : ℝ) = ∑ v ∈ T, (count L' v I : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  have hfac := finprod_heightOneSpectrum_factorization' (K := L') hI
  have hsub : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 L') =>
      (v.asIdeal : FractionalIdeal (𝓞 L')⁰ L') ^ count L' v I) ⊆ T := by
    intro v wed_100
    by_contra h_loc_17048
    exact wed_100 (by dsimp only; rw [show count L' v I = 0 from by_contra fun h => h_loc_17048 (hT v h), zpow_zero])
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at hfac
  conv_lhs => rw [← hfac]
  rw [map_prod, Rat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow]
  · intro v _
    rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast]
    exact zpow_ne_zero _ (Nat.cast_ne_zero.2 fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

theorem height_one_place_condition_1 : scaled_log_norm_le_finsum_place_weights := by
  intro L L' _ _ _ _ _ I hI0
  classical
  haveI : Module.Finite (𝓞 L) (𝓞 L') := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 L')
  haveI : Module.IsTorsionFree (𝓞 L) (𝓞 L') := isTorsionFree_iff_algebraMap_injective.2
    ((RingHom.injective_iff_ker_eq_bot _).2 (RingOfIntegers.ker_algebraMap_eq_bot L L'))
  haveI : ∀ w : HeightOneSpectrum (𝓞 L), Fintype (w.asIdeal.primesOver (𝓞 L')) := fun w => Fintype.ofFinite _
  let ratio : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.primesOver (𝓞 L') → ℝ := fun w q =>
    (count L' (height_one_prime_over_1 w q) I : ℝ) / (q.1.ramificationIdx (𝓞 L) : ℝ)
  choose complexity_select_option aeval_factorization using fun w : HeightOneSpectrum (𝓞 L) =>
    Finset.exists_max_image Finset.univ (ratio w) Finset.univ_nonempty
  set T := (Filter.eventually_cofinite.1 (finite_factors (K := L') I)).toFinset with h_arg_14208
  have hT : ∀ v, count L' v I ≠ 0 → v ∈ T := fun v h => by simpa [T] using h
  set U := T.image (restrict_height_one_prime_1 (L := L))
  have exh_100 : ∀ w q, fractional_ideal_place_weight w (height_one_prime_over_1 w q) I = ratio w q * Real.log (Ideal.absNorm w.asIdeal) := by
    intro w q
    have he : (0 : ℝ) < q.1.ramificationIdx (𝓞 L) := by
      haveI := q.2.1
      exact_mod_cast Ideal.ramificationIdx_pos q.1 (𝓞 L)
    have hP : (0 : ℝ) < placeOrder_1 w (Ideal.absNorm w.asIdeal : L) := by exact_mod_cast place_order_abs_norm_pos w
    unfold fractional_ideal_place_weight
    rw [place_order_algebra_map]
    push_cast
    simp only [ratio]
    field_simp
  have house_zero_2 : ∀ w, w ∉ U → fractional_ideal_place_weight w (height_one_prime_over_1 w (complexity_select_option w)) I = 0 := by
    intro w hw
    rw [exh_100]
    have h0 : count L' (height_one_prime_over_1 w (complexity_select_option w)) I = 0 := by
      by_contra h
      exact hw (Finset.mem_image.2 ⟨_, hT _ h, restrict_prime_over w _⟩)
    simp [ratio, h0]
  have hsupp : Function.support (fun w => fractional_ideal_place_weight w (height_one_prime_over_1 w (complexity_select_option w)) I) ⊆ U := fun w hw => by
    by_contra h
    exact hw (house_zero_2 w h)
  refine ⟨fun w => height_one_prime_over_1 w (complexity_select_option w), fun w => height_one_prime_over_is_above w _, U.finite_toSet.subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, log_norm_ideal_product hI0 T hT,
    ← Finset.sum_fiberwise_of_maps_to (g := restrict_height_one_prime_1 (L := L)) (t := U) (fun v wed_100 => Finset.mem_image_of_mem _ wed_100)]
  have hd : finrank ℚ L' = finrank ℚ L * finrank L L' := (Module.finrank_mul_finrank ℚ L L').symm
  have h_mem_842 : finrank (𝓞 L) (𝓞 L') = finrank L L' := (IsFractionRing.finrank_eq (𝓞 L) L (𝓞 L') L').symm
  have h_loc_9470 : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  have h_loc_11313 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hinner : ∑ v ∈ T with restrict_height_one_prime_1 v = w, (count L' v I : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      ∑ q : w.asIdeal.primesOver (𝓞 L'),
        (count L' (height_one_prime_over_1 w q) I : ℝ) * Real.log (Ideal.absNorm (height_one_prime_over_1 w q).asIdeal) := by
    refine Finset.sum_bij_ne_zero (fun v wed_100 _ => ⟨v.asIdeal, v.isPrime, ⟨by
        rw [← (Finset.mem_filter.1 wed_100).2]
        rfl⟩⟩) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ _ => rfl)
    · intro a _ _ b _ _ h
      exact HeightOneSpectrum.ext (congrArg Subtype.val h)
    · intro q _ hq
      refine ⟨height_one_prime_over_1 w q, Finset.mem_filter.2 ⟨hT _ fun h0 => hq (by rw [h0]; simp),
        restrict_prime_over w q⟩, hq, rfl⟩
  have h_le_5243 : 0 ≤ Real.log (Ideal.absNorm w.asIdeal : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)))
  have hbound : ∑ q : w.asIdeal.primesOver (𝓞 L'),
      (count L' (height_one_prime_over_1 w q) I : ℝ) * Real.log (Ideal.absNorm (height_one_prime_over_1 w q).asIdeal) ≤
        (finrank L L' : ℝ) * (ratio w (complexity_select_option w) * Real.log (Ideal.absNorm w.asIdeal)) := by
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := 𝓞 L) (S := 𝓞 L') w.asIdeal
    rw [h_mem_842] at hsum
    calc _ = ∑ q : w.asIdeal.primesOver (𝓞 L'), ((q.1.ramificationIdx (𝓞 L) * q.1.inertiaDeg (𝓞 L) : ℕ) : ℝ) *
          (ratio w q * Real.log (Ideal.absNorm w.asIdeal)) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have he : (0 : ℝ) < q.1.ramificationIdx (𝓞 L) := by
            haveI := q.2.1
            exact_mod_cast Ideal.ramificationIdx_pos q.1 (𝓞 L)
          rw [abs_norm_prime_over, Real.log_pow]
          simp only [ratio]
          push_cast
          field_simp
      _ ≤ ∑ q : w.asIdeal.primesOver (𝓞 L'), ((q.1.ramificationIdx (𝓞 L) * q.1.inertiaDeg (𝓞 L) : ℕ) : ℝ) *
          (ratio w (complexity_select_option w) * Real.log (Ideal.absNorm w.asIdeal)) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((aeval_factorization w).2 q (Finset.mem_univ _)) h_le_5243) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, hsum]
  rw [hinner, exh_100, hd, Nat.cast_mul]
  rw [show (finrank ℚ L : ℝ) / (finrank ℚ L * finrank L L') = 1 / finrank L L' by field_simp,
    div_mul_eq_mul_div, one_mul, div_le_iff₀ h_loc_9470]
  linarith

end w_arith.AbelianHeights_1.Neron_1.number_ring_condition_3
