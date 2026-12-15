import P.Algebraic_M91589

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1

section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem dominates_div {κ : Type} {g : κ → K} {f : K} (h : Dominates_1 k g f) (c : K) :
    Dominates_1 k (fun j => g j / c) (f / c) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  refine ⟨j, ?_⟩
  simp only [div_eq_inv_mul, map_mul]
  exact IsOrderedMonoid.mul_le_mul_right _ _ hj _

private theorem dominates_of_mem_span {κ : Type} [Finite κ] [Nonempty κ] {m : ℕ} {g : κ → K}
    {v : Fin m → K} (wed_100 : ∀ i, Dominates_1 k g (v i)) {f : K}
    (hf : f ∈ Submodule.span k (Set.range v)) : Dominates_1 k g f := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hf
  intro O hO
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (g j)
  refine ⟨j, Valuation.map_sum_le _ fun i _ => ?_⟩
  obtain ⟨j', hj'⟩ := wed_100 i O hO
  rw [Algebra.smul_def, map_mul]
  have hc : O.valuation (algebraMap k K (c i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hO _)
  calc O.valuation (algebraMap k K (c i)) * O.valuation (v i) ≤ O.valuation (v i) :=
        mul_le_of_le_one_left' hc
    _ ≤ O.valuation (g j') := hj'
    _ ≤ O.valuation (g j) := hj j'

private theorem adjoin_ratios_append_eq {m l : ℕ} (w : Fin m → K) (ζ : Fin l → K)
    (hζ : ∀ i, ζ i ∈ Submodule.span k (Set.range w)) (t : K) :
    adjoin_ratios_of_span k (Fin.append ζ w) t = adjoin_ratios_of_span k w t := by
  unfold adjoin_ratios_of_span
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hζ j)
      simp only [Fin.append_left, SetLike.mem_coe, ← hc, Finset.sum_div, smul_div_assoc]
      exact Subalgebra.sum_mem _ fun i _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) i)) _
    · simp only [Fin.append_right, SetLike.mem_coe]
      exact Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) j)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    apply Algebra.subset_adjoin
    exact ⟨Fin.natAdd l i, by simp⟩

end

theorem arithmetic_valuation : arithmetic_valuation_condition_1 := by
  intro h_loc_21568 h_loc_4808 h_loc_23854 h_arg_13599 h_loc_12715 h_arg_1377 k K _ _ _ _ n d y hY hn hinj h0 h1
  obtain ⟨Y, h_arg_917⟩ := h_loc_23854 k K n d y hY hn hinj h0 h1
  obtain ⟨M, N, w, s, hw0, htop, hdom, hch⟩ := h_arg_1377 k K Y
    (fun R => ∃ (z : Fin n → K) (a : Fin n → ℕ), AnalyticGroupCoordinatesAtOne y R z a) fun b q hq => by
      obtain ⟨eval2_smul_of_is_homogeneous, hloc⟩ := h_arg_917 b
      obtain ⟨z, a, hz⟩ := hloc q hq
      obtain ⟨u, hu, hzu⟩ := h_loc_12715 k K n (d + 2) y (Y.exists_chart_for_parameter_fiber b) q z a
        (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩) hz
      have hu0 : (u : K) ≠ 0 := fun h => hu (by
        rw [show u = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
      exact ⟨u, hu, z, a, (h_arg_13599 k K (Y.exists_chart_for_parameter_fiber b) u u.2 hu0).2.1 eval2_smul_of_is_homogeneous, hzu⟩
  obtain ⟨ζ, h_arg_6076, prime_measure_eq_1, h_arg_10038, h_arg_9091⟩ := h_loc_21568 k K (Fin (M + 1)) n w 0 hn (by simp [hw0])
    (by simpa [hw0] using htop)
  obtain ⟨D, hD⟩ := (h_loc_4808 k K n).1 _ h_arg_10038
  choose z a hza using fun b => (hch b).2
  have : Nonempty (Fin N) := by
    obtain ⟨j, -⟩ := hdom 0 ⊤ fun _ => ValuationSubring.mem_top _
    exact ⟨j⟩
  have h_loc_4452 : ∀ i, Dominates_1 k ζ (Fin.append ζ w i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact fun O _ => ⟨j, le_rfl⟩
    · simpa only [Fin.append_right] using h_arg_9091 j
  have hlo_119 : ∀ i, Dominates_1 k (w ∘ s) (Fin.append ζ w i) := by
    intro i
    refine dominates_of_mem_span hdom ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using h_arg_6076 j
    · rw [Fin.append_right]
      exact Submodule.subset_span (Set.mem_range_self (f := w) j)
  have hr : ∀ b, adjoin_ratios_of_span k (fun i => Fin.append ζ w i / ζ 0)
      (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) = adjoin_ratios_of_span k w (w (s b)) := by
    intro b
    rw [← adjoin_ratios_append_eq w ζ h_arg_6076 (w (s b))]
    unfold adjoin_ratios_of_span
    congr 2
    funext i
    simp only [Fin.append_right, div_div_div_cancel_right₀ prime_measure_eq_1]
  exact ⟨{
    M := n + 1 + (M + 1)
    N := N
    w := fun i => Fin.append ζ w i / ζ 0
    o := Fin.castAdd (M + 1)
    s := fun b => Fin.natAdd (n + 1) (s b)
    z := z
    a := a
    D := D
    one := by simp only [Fin.append_left]; exact div_self prime_measure_eq_1
    basis := by simpa only [Fin.append_left] using h_arg_10038
    dual := fun i j => by simpa only [Fin.append_left] using hD i j
    ne := fun b => div_ne_zero (by simpa only [Fin.append_right] using (hch b).1) prime_measure_eq_1
    top := by
      rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h1 : w i / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) i, by simp⟩
      have h2 : 1 / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) 0, by simp [hw0]⟩
      have h3 := IntermediateField.div_mem _ h1 h2
      rwa [div_div_div_cancel_right₀ prime_measure_eq_1, div_one] at h3
    dom := fun i => ⟨by
        convert dominates_div (h_loc_4452 i) (ζ 0) using 1
        funext j
        simp,
      by
        convert dominates_div (hlo_119 i) (ζ 0) using 1
        funext j
        simp⟩
    exists_chart_for_parameter_fiber := fun b => by
      obtain ⟨eval2_smul_of_is_homogeneous, hc⟩ := hza b
      exact ⟨by rw [hr b]; exact eval2_smul_of_is_homogeneous, by rw [hr b]; exact hc⟩ }⟩

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
