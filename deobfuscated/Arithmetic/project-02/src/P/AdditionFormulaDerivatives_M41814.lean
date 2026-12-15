import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace finite_valuation_span_tests

open Submodule

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

theorem smul_mem_integral_differential_span {V : ValuationSubring K} {S : Set W} {a : K} (ha : a ∈ V) {u : W}
    (hu : u ∈ span V S) : a • u ∈ span V S :=
  Submodule.smul_mem _ (⟨a, ha⟩ : V) hu

theorem mem_field_span_of_mem_valuation_span {V : ValuationSubring K} {S : Set W} {u : W} (hu : u ∈ span V S) :
    u ∈ span K S :=
  Submodule.span_le_restrictScalars V K S hu

theorem sum_smul_mem_1 {V : ValuationSubring K} {e : Finset W} {f : W → K}
    (hf : ∀ j ∈ e, f j ∈ V) : ∑ j ∈ e, f j • j ∈ span V (e : Set W) :=
  Submodule.sum_mem _ fun j hj => smul_mem_integral_differential_span (hf j hj) (subset_span hj)

theorem coeff_mem_of_mem_span {V : ValuationSubring K} {e : Finset W} (he : LinearIndepOn K id (e : Set W))
    (x : W → K) {u : W} (hx : u = ∑ j ∈ e, x j • j) (hu : u ∈ span V (e : Set W)) :
    ∀ j ∈ e, x j ∈ V := by
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hu
  have hf' : ∑ j ∈ e, (f j : K) • j = u := hf
  intro j hj
  have h0 := linearIndepOn_finset_iff.mp he (fun j => x j - (f j : K)) (by
    simp only [id, sub_smul, Finset.sum_sub_distrib]
    rw [← hx, hf', sub_self]) j hj
  have : x j = f j := sub_eq_zero.mp h0
  rw [this]
  exact (f j).2

theorem exists_filtered_section_pair (V : ValuationSubring K) (G : Finset W) :
    ∃ e ⊆ G, LinearIndepOn K id (e : Set W) ∧ ∀ g ∈ G, g ∈ span V (e : Set W) := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨∅, subset_refl _, by simp, by simp⟩
  | insert g G hg ih =>
    obtain ⟨e, heG, he, h_loc_10555⟩ := ih
    by_cases h1 : g ∈ span V (e : Set W)
    · refine ⟨e, heG.trans (Finset.subset_insert _ _), he, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      exacts [h1, h_loc_10555 x hx]
    by_cases h2 : g ∈ span K (e : Set W)
    · obtain ⟨l, -, hl⟩ := Submodule.mem_span_finset.mp h2
      have h_loc_9509 : ∃ j ∈ e, l j ∉ V := by
        by_contra hc
        simp only [not_exists, not_and, not_not] at hc
        exact h1 (hl ▸ sum_smul_mem_1 hc)
      obtain ⟨derivation_coordinate_eq_sum, hj1, h_arg_11773⟩ := h_loc_9509
      obtain ⟨eventually_eq_of_equal_invariants, hj0, hmax⟩ := e.exists_max_image (fun j => V.valuation (l j)) ⟨derivation_coordinate_eq_sum, hj1⟩
      have hlo_200 : l eventually_eq_of_equal_invariants ∉ V := by
        intro h
        apply h_arg_11773
        rw [← V.valuation_le_one_iff] at h ⊢
        exact (hmax derivation_coordinate_eq_sum hj1).trans h
      have eva_108 : l eventually_eq_of_equal_invariants ≠ 0 := fun h => hlo_200 (h ▸ V.zero_mem)
      have hinv : (l eventually_eq_of_equal_invariants)⁻¹ ∈ V := (V.mem_or_inv_mem _).resolve_left hlo_200
      have height_cons_one_le_sum : V.valuation (l eventually_eq_of_equal_invariants) ≠ 0 := by simpa using eva_108
      have h_loc_21538 : eventually_eq_of_equal_invariants ∈ span V ((insert g (e.erase eventually_eq_of_equal_invariants) : Finset W) : Set W) := by
        have hsplit : g = l eventually_eq_of_equal_invariants • eventually_eq_of_equal_invariants + ∑ j ∈ e.erase eventually_eq_of_equal_invariants, l j • j := by
          rw [← hl]
          exact (Finset.add_sum_erase e (fun j => l j • j) hj0).symm
        have h_loc_13523 : eventually_eq_of_equal_invariants = (l eventually_eq_of_equal_invariants)⁻¹ • g - ∑ j ∈ e.erase eventually_eq_of_equal_invariants, ((l eventually_eq_of_equal_invariants)⁻¹ * l j) • j := by
          rw [hsplit, smul_add, smul_smul, inv_mul_cancel₀ eva_108, one_smul, Finset.smul_sum]
          simp [smul_smul]
        have hmem : (l eventually_eq_of_equal_invariants)⁻¹ • g - ∑ j ∈ e.erase eventually_eq_of_equal_invariants, ((l eventually_eq_of_equal_invariants)⁻¹ * l j) • j ∈
            span V ((insert g (e.erase eventually_eq_of_equal_invariants) : Finset W) : Set W) := by
          refine Submodule.sub_mem _ (smul_mem_integral_differential_span hinv (subset_span (by simp)))
            (Submodule.sum_mem _ fun j hj => smul_mem_integral_differential_span ?_ (subset_span ?_))
          · rw [← V.valuation_le_one_iff, map_mul, map_inv₀]
            exact (inv_mul_le_one₀ (zero_lt_iff.mpr height_cons_one_le_sum)).mpr
              (hmax j (Finset.mem_of_mem_erase hj))
          · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)
        rwa [← h_loc_13523] at hmem
      have h_mem_2098 : ∀ j ∈ e, j ∈ span V ((insert g (e.erase eventually_eq_of_equal_invariants) : Finset W) : Set W) := by
        intro j hj
        by_cases hj' : j = eventually_eq_of_equal_invariants
        · rw [hj']
          exact h_loc_21538
        · exact subset_span (by simp [hj', hj])
      refine ⟨insert g (e.erase eventually_eq_of_equal_invariants),
        Finset.insert_subset_insert _ ((Finset.erase_subset _ _).trans heG), ?_, ?_⟩
      · have hind : LinearIndepOn K id ((e.erase eventually_eq_of_equal_invariants : Finset W) : Set W) :=
          he.mono (by simp [Finset.coe_erase])
        rw [Finset.coe_insert]
        refine hind.insert ?_
        simp only [id, Set.image_id']
        intro h_arg_9848
        apply he.notMem_span hj0
        have hsub : ((insert g (e.erase eventually_eq_of_equal_invariants) : Finset W) : Set W) ⊆
            span K ((e.erase eventually_eq_of_equal_invariants : Finset W) : Set W) := by
          rw [Finset.coe_insert]
          exact Set.insert_subset h_arg_9848 subset_span
        have := Submodule.span_le.mpr hsub (mem_field_span_of_mem_valuation_span h_loc_21538)
        simpa [Finset.coe_erase] using this
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact subset_span (by simp)
        · exact Submodule.span_le.mpr h_mem_2098 (h_loc_10555 x hx)
    · refine ⟨insert g e, Finset.insert_subset_insert _ heG, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact he.insert (by simpa using h2)
      · intro x hx
        have hmono : span V (e : Set W) ≤ span V ((insert g e : Finset W) : Set W) :=
          Submodule.span_mono (by simp [Set.subset_insert])
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact subset_span (by simp)
        · exact hmono (h_loc_10555 x hx)

variable {Ω : Type} [Field Ω] [Algebra Ω K]

variable (Ω) in
theorem exists_finite_valuation_test_2 (Y : Set K) (r : K) (hr : r ∈ Algebra.adjoin Ω Y) :
    ∃ A : Finset Ω, ∀ V : ValuationSubring K, Y ⊆ V → ∀ c ∈ V,
      (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → c * r ∈ V := by
  classical
  have h : r ∈ Subalgebra.toSubmodule (Algebra.adjoin Ω Y) := hr
  rw [Algebra.adjoin_eq_span] at h
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h
  refine ⟨Finset.univ.image f, fun V hY c hc hA => ?_⟩
  have nonvanishing_on_closed_ball_of_frequently : Submonoid.closure Y ≤ V.toSubring.toSubmonoid := Submonoid.closure_le.mpr hY
  rw [← hfg, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, ← mul_assoc]
  exact mul_mem (hA _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) (nonvanishing_on_closed_ball_of_frequently (g i).2)

theorem ideal_height_bound_of_extension (V : ValuationSubring K) (R : Subring K) (p : Polynomial R) (hp : p.Monic)
    (x c : K) (hpx : Polynomial.aeval x p = 0) (hc : c ∈ V)
    (h_loc_16179 : ∀ i, c * (p.coeff i : K) ∈ V) : c * x ∈ V := by
  classical
  set q := p.map (algebraMap R K) with h_arg_1052
  have hq : q.Monic := hp.map _
  have h_loc_6467 : Polynomial.eval₂ (RingHom.id K) x q = 0 := by
    rw [h_arg_1052, Polynomial.eval₂_map]
    simpa [Polynomial.aeval_def] using hpx
  have h0 := Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id K) (s := c) h_loc_6467
  set Q := q.scaleRoots c with h_loc_22225
  have hQ : Q.Monic := (Polynomial.monic_scaleRoots_iff c).mpr hq
  have h_le_5864 : (Q.coeffs : Set K) ⊆ V.toSubring := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hz
    show Q.coeff i ∈ V
    rw [h_loc_22225, Polynomial.coeff_scaleRoots]
    by_cases hi : i < q.natDegree
    · obtain ⟨k, hk⟩ : ∃ k, q.natDegree - i = k + 1 := ⟨q.natDegree - i - 1, by omega⟩
      rw [hk, pow_succ, h_arg_1052, Polynomial.coeff_map]
      have := mul_mem (h_loc_16179 i) (pow_mem hc k)
      convert this using 1
      show ((p.coeff i : R) : K) * (c ^ k * c) = c * (p.coeff i : K) * c ^ k
      ring
    · rw [Nat.sub_eq_zero_of_le (not_lt.mp hi), pow_zero, mul_one]
      rcases (not_lt.mp hi).eq_or_lt with h | h
      · rw [← h, hq.coeff_natDegree]
        exact V.one_mem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
        exact V.zero_mem
  have hint : IsIntegral V.toSubring (c * x) := by
    refine ⟨Q.toSubring _ h_le_5864, (Polynomial.monic_toSubring _ _ _).mpr hQ, ?_⟩
    rw [← Polynomial.map_toSubring Q V.toSubring h_le_5864, Polynomial.eval₂_map] at h0
    exact h0
  have nonvanishing_on_closed_ball_of_frequently : IsIntegrallyClosedIn V.toSubring K := inferInstanceAs (IsIntegrallyClosedIn V K)
  exact Subring.isIntegrallyClosedIn_iff.mp nonvanishing_on_closed_ball_of_frequently hint

variable (Ω) in
theorem addition_formula_derivatives (G e : Finset W) (w : W) (heG : e ⊆ G) (he : LinearIndepOn K id (e : Set W))
    (h_loc_10555 : ∀ g ∈ G, g ∈ span K (e : Set W))
    (hw : ∀ V : ValuationSubring K, (∀ a, algebraMap Ω K a ∈ V) → w ∈ exists_kernel_vector_or_bounded_multiplier G V) :
    ∃ A : Finset Ω, ∀ (V : ValuationSubring K) (c : K), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → (∀ g ∈ G, g ∈ span V (e : Set W)) →
        c • w ∈ exists_kernel_vector_or_bounded_multiplier G V := by
  classical
  have hy : ∀ g, ∃ y : W → K, g ∈ G → ∑ j ∈ e, y j • j = g := fun g => by
    by_cases hg : g ∈ G
    · obtain ⟨y, -, hy⟩ := Submodule.mem_span_finset.mp (h_loc_10555 g hg)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => (hg h).elim⟩
  choose y hy using hy
  have hwK : w ∈ span K (e : Set W) := by
    have h1 : w ∈ span K (G : Set W) := mem_field_span_of_mem_valuation_span (hw ⊤ fun _ => trivial)
    exact Submodule.span_le.mpr (fun g hg => h_loc_10555 g hg) h1
  obtain ⟨x, -, hx⟩ := Submodule.mem_span_finset.mp hwK
  set Y : Finset K := G.biUnion fun g => e.image (y g) with h_loc_21456
  set s : Set K := Set.range (algebraMap Ω K) ∪ (Y : Set K) with h_arg_579
  have h_loc_6219 : ∀ V : ValuationSubring K, (∀ g ∈ G, g ∈ span V (e : Set W)) → (Y : Set K) ⊆ V := by
    intro V hV z hz
    simp only [h_loc_21456, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨g, hg, j, hj, rfl⟩ := hz
    exact coeff_mem_of_mem_span he (y g) (hy g hg).symm (hV g hg) j hj
  have hint : ∀ j ∈ e, IsIntegral (Subring.closure s) (x j) := by
    intro j hj
    have hmem : x j ∈ (⨅ V : {V : ValuationSubring K // s ⊆ V.toSubring}, V.1.toSubring) := by
      rw [Subring.mem_iInf]
      rintro ⟨V, hV⟩
      have h_mem_2487 : ∀ a, algebraMap Ω K a ∈ V := fun a => hV (Or.inl ⟨a, rfl⟩)
      have hG : ∀ g ∈ G, g ∈ span V (e : Set W) := by
        intro g hg
        rw [← hy g hg]
        refine sum_smul_mem_1 fun j hj => hV (Or.inr ?_)
        simp only [h_loc_21456, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image]
        exact ⟨g, hg, j, hj, rfl⟩
      have hwV : w ∈ span V (e : Set W) := Submodule.span_le.mpr (fun g hg => hG g hg) (hw V h_mem_2487)
      exact coeff_mem_of_mem_span he x hx.symm hwV j hj
    rw [iInf_valuationSubring_superset] at hmem
    exact hmem
  have hp : ∀ j, ∃ p : Polynomial (Subring.closure s), j ∈ e →
      p.Monic ∧ Polynomial.aeval (x j) p = 0 := fun j => by
    by_cases hj : j ∈ e
    · obtain ⟨p, hm, hpx⟩ := hint j hj
      exact ⟨p, fun _ => ⟨hm, by rw [Polynomial.aeval_def]; exact hpx⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose p hp using hp
  have h_loc_24145 : ∀ r : K, ∃ A : Finset Ω, r ∈ Subring.closure s → ∀ V : ValuationSubring K,
      (Y : Set K) ⊆ V → ∀ c ∈ V, (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → c * r ∈ V := by
    intro r
    by_cases hr : r ∈ Subring.closure s
    · have hr' : r ∈ Algebra.adjoin Ω (Y : Set K) := by
        rw [Algebra.mem_adjoin_iff]
        exact hr
      obtain ⟨A, hA⟩ := exists_finite_valuation_test_2 Ω _ r hr'
      exact ⟨A, fun _ => hA⟩
    · exact ⟨∅, fun h => (hr h).elim⟩
  choose Af h_finite_2 using h_loc_24145
  refine ⟨e.biUnion fun j => (p j).support.biUnion fun i => Af ((p j).coeff i : K), ?_⟩
  intro V c hc h_loc_24499 h_mem_389
  have hY := h_loc_6219 V h_mem_389
  have hcx : ∀ j ∈ e, c * x j ∈ V := by
    intro j hj
    obtain ⟨hm, hpx⟩ := hp j hj
    refine ideal_height_bound_of_extension V _ (p j) hm (x j) c hpx hc fun i => ?_
    by_cases hi : i ∈ (p j).support
    · exact h_finite_2 _ ((p j).coeff i).2 V hY c hc fun a ha =>
        h_loc_24499 a (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr ⟨i, hi, ha⟩⟩)
    · rw [Polynomial.notMem_support_iff.mp hi]
      simp
  have hsum : ∑ j ∈ e, (c * x j) • j ∈ span V (e : Set W) := sum_smul_mem_1 hcx
  rw [← hx, Finset.smul_sum]
  simp_rw [smul_smul]
  exact Submodule.span_mono (Finset.coe_subset.mpr heG) hsum

end finite_valuation_span_tests

theorem finite_valuation_span_tests : subobject_modular_independence_condition := by
  intro Ω K W _ _ _ _ _ G w hw
  classical
  have hA : ∀ e : Finset W, ∃ A : Finset Ω, e ⊆ G → LinearIndepOn K id (e : Set W) →
      (∀ g ∈ G, g ∈ Submodule.span K (e : Set W)) → ∀ (V : ValuationSubring K) (c : K), c ∈ V →
        (∀ a ∈ A, c * algebraMap Ω K a ∈ V) →
          (∀ g ∈ G, g ∈ Submodule.span V (e : Set W)) → c • w ∈ exists_kernel_vector_or_bounded_multiplier G V := by
    intro e
    by_cases h : e ⊆ G ∧ LinearIndepOn K id (e : Set W) ∧
        ∀ g ∈ G, g ∈ Submodule.span K (e : Set W)
    · obtain ⟨A, hA⟩ := finite_valuation_span_tests.addition_formula_derivatives Ω G e w h.1 h.2.1 h.2.2 hw
      exact ⟨A, fun _ _ _ => hA⟩
    · exact ⟨∅, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  choose Af h_finite_2 using hA
  refine ⟨G.powerset.biUnion Af, fun V c hc h_loc_24499 => ?_⟩
  obtain ⟨e, heG, he, h_loc_10555⟩ := finite_valuation_span_tests.exists_filtered_section_pair V G
  exact h_finite_2 e heG he (fun g hg => finite_valuation_span_tests.mem_field_span_of_mem_valuation_span (h_loc_10555 g hg)) V c hc
    (fun a ha => h_loc_24499 a (Finset.mem_biUnion.mpr ⟨e, Finset.mem_powerset.mpr heG, ha⟩)) h_loc_10555

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
