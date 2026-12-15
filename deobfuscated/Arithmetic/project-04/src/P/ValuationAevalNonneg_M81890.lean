import Mathlib
import P.DifferentialGeneratingSystem_M24674

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.E

namespace ValuedPolynomial_3

open Polynomial residue_matrix_condition_6.G

section valuation_subring_index_condition

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K] {s : K}
  {v : AddValuation K (WithTop ℤ)} {π : K}

theorem uniformizer_valuation_formula (wed_100 : uniformizer_condition_2 (κ := κ) s v π) (c : κ) :
    0 ≤ v (algebraMap κ K c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [wed_100.1 c hc]

theorem valuation_aeval_nonneg (wed_100 : uniformizer_condition_2 (κ := κ) s v π) (f : κ[X]) :
    0 ≤ v (aeval s f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) (v.map_add _ _)
  | monomial n c =>
    rw [aeval_monomial, v.map_mul, v.map_pow]
    exact add_nonneg (uniformizer_valuation_formula wed_100 c) (nsmul_nonneg wed_100.2.1 n)

theorem valuation_kernel_generator (wed_100 : uniformizer_condition_2 (κ := κ) s v π) (u : κ[X]) (hu : IsUnit u) :
    v (aeval s u) = 0 := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hu
  rw [aeval_C]
  exact wed_100.1 r hr.ne_zero

theorem aeval_ne_zero_of_transcendental (hs : Transcendental κ s) {f : κ[X]} (hf : f ≠ 0) :
    aeval s f ≠ 0 := fun h => hs ⟨f, hf, h⟩

theorem uniformizer_power_relation (wed_100 : uniformizer_condition_2 (κ := κ) s v π) {p q : κ[X]} (hp : Irreducible p)
    (hq : Irreducible q) (hpos : 0 < v (aeval s p)) :
    v (aeval s q) = 0 ∨ v (aeval s q) = v (aeval s p) := by
  by_cases hd : p ∣ q
  · obtain ⟨c, rfl⟩ := hd
    have hc : IsUnit c := (hq.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
    right
    rw [map_mul, v.map_mul, valuation_kernel_generator wed_100 c hc, add_zero]
  · left
    have hcop : IsCoprime p q := (Irreducible.coprime_iff_not_dvd hp).mpr hd
    obtain ⟨a, b, hab⟩ := hcop
    refine le_antisymm ?_ (valuation_aeval_nonneg wed_100 q)
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 : v (aeval s (a * p + b * q)) = 0 := by rw [hab, map_one, v.map_one]
    have h2 : 0 < v (aeval s (a * p + b * q)) := by
      rw [map_add, map_mul, map_mul]
      refine lt_of_lt_of_le (lt_min ?_ ?_) (v.map_add _ _)
      · rw [v.map_mul]; exact lt_of_lt_of_le hpos (le_add_of_nonneg_left (valuation_aeval_nonneg wed_100 a))
      · rw [v.map_mul]; exact lt_of_lt_of_le hlt (le_add_of_nonneg_left (valuation_aeval_nonneg wed_100 b))
    rw [h1] at h2
    exact lt_irrefl _ h2

theorem uniformizer_comparison (wed_100 : uniformizer_condition_2 (κ := κ) s v π) {p : κ[X]}
    (hp : Irreducible p) (e : ℕ) (he : v (aeval s p) = ((e : ℤ) : WithTop ℤ)) (hpos : 0 < e)
    (f : κ[X]) (hf : f ≠ 0) :
    ∃ n : ℕ, v (aeval s f) = (((n : ℤ) * e : ℤ) : WithTop ℤ) := by
  have h_lt_1150 : 0 < v (aeval s p) := by rw [he]; exact_mod_cast hpos
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hf
  | unit u hu => exact ⟨0, by rw [valuation_kernel_generator wed_100 u hu]; simp⟩
  | mul a i ha hi ih =>
    obtain ⟨n, hn⟩ := ih ha
    rcases uniformizer_power_relation wed_100 hp hi h_lt_1150 with h | h
    · exact ⟨n, by rw [map_mul, v.map_mul, h, zero_add, hn]⟩
    · refine ⟨n + 1, ?_⟩
      rw [map_mul, v.map_mul, h, hn, he, ← WithTop.coe_add]
      congr 1
      push_cast
      ring

theorem uniformizer_adjoin_formula (wed_100 : uniformizer_condition_2 (κ := κ) s v π) {p : κ[X]}
    (hp : Irreducible p) (e : ℕ) (he : v (aeval s p) = ((e : ℤ) : WithTop ℤ))
    (hpos : 0 < e) (c : IntermediateField.adjoin κ {s}) (hc : c ≠ 0) :
    ∃ t : ℤ, v (c : K) = ((t * e : ℤ) : WithTop ℤ) := by
  obtain ⟨f, g, hfg⟩ := (IntermediateField.mem_adjoin_simple_iff (F := κ) (c : K)).mp c.2
  have hc' : (c : K) ≠ 0 := by exact_mod_cast hc
  have hg : aeval s g ≠ 0 := by intro h; rw [h, div_zero] at hfg; exact hc' hfg
  have hf : aeval s f ≠ 0 := by intro h; rw [h, zero_div] at hfg; exact hc' hfg
  have hg0 : g ≠ 0 := by rintro rfl; exact hg (map_zero _)
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by rintro rfl; exact hf (map_zero _)
  obtain ⟨exists_extension_matrix_data, exists_bounded_lattice_generators_1⟩ := uniformizer_comparison wed_100 hp e he hpos f eq_zero_of_rat_mul_integral
  obtain ⟨polynomial_family_relation_of_det_bound, hng⟩ := uniformizer_comparison wed_100 hp e he hpos g hg0
  have hmul : (c : K) * aeval s g = aeval s f := by rw [hfg, div_mul_cancel₀ _ hg]
  obtain ⟨t0, exc_101⟩ := WithTop.ne_top_iff_exists.mp (fun h => hc' ((v.top_iff).mp h))
  have h3 := congrArg v hmul
  rw [v.map_mul, exists_bounded_lattice_generators_1, hng, ← exc_101, ← WithTop.coe_add, WithTop.coe_inj] at h3
  exact ⟨(exists_extension_matrix_data : ℤ) - polynomial_family_relation_of_det_bound, by rw [← exc_101]; congr 1; linarith⟩

theorem coeff_zero_of_power_relation (wed_100 : uniformizer_condition_2 (κ := κ) s v π) {p : κ[X]}
    (hp : Irreducible p) (e : ℕ) (he : v (aeval s p) = ((e : ℤ) : WithTop ℤ)) (hpos : 0 < e) :
    LinearIndependent (IntermediateField.adjoin κ {s}) (fun i : Fin e => π ^ (i : ℕ)) := by
  classical
  rw [linearIndependent_iff']
  intro S g hsum i hi
  by_contra hgi
  set T := S.filter (fun j => g j ≠ 0) with hT
  have h_ne_zero_192 : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have com_102 : ∀ j ∈ T, ∃ t : ℤ, v (g j • π ^ (j : ℕ)) = ((t * e + (j : ℕ) : ℤ) : WithTop ℤ) := by
    intro j hj
    obtain ⟨t, ht⟩ := uniformizer_adjoin_formula wed_100 hp e he hpos (g j) (Finset.mem_filter.mp hj).2
    refine ⟨t, ?_⟩
    rw [Algebra.smul_def, v.map_mul, v.map_pow, wed_100.2.2, IntermediateField.algebraMap_apply, ht,
      ← WithTop.coe_one, ← WithTop.coe_nsmul, ← WithTop.coe_add, nsmul_one]
  obtain ⟨i0, h_arg_12278, stable_subspace_of_commuting_span⟩ := T.exists_min_image (fun j => v (g j • π ^ (j : ℕ))) h_ne_zero_192
  obtain ⟨t0, exc_101⟩ := com_102 i0 h_arg_12278
  have hlt : ∀ j ∈ T.erase i0, v (g i0 • π ^ (i0 : ℕ)) < v (g j • π ^ (j : ℕ)) := by
    intro j hj
    obtain ⟨hji, h_loc_10535⟩ := Finset.mem_erase.mp hj
    refine lt_of_le_of_ne (stable_subspace_of_commuting_span j h_loc_10535) ?_
    intro heq
    obtain ⟨affine_row_derivative, integral_polynomial_relation_holds⟩ := com_102 j h_loc_10535
    rw [exc_101, integral_polynomial_relation_holds, WithTop.coe_inj] at heq
    apply hji
    apply Fin.ext
    have hm1 : (t0 * e + ((i0 : ℕ) : ℤ)) % (e : ℤ) = (i0 : ℕ) := by
      rw [add_comm, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i0.2)
    have par_101 : (affine_row_derivative * e + ((j : ℕ) : ℤ)) % (e : ℤ) = (j : ℕ) := by
      rw [add_comm, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.2)
    rw [heq, par_101] at hm1
    exact_mod_cast hm1
  have h_loc_15213 : ∑ j ∈ T, g j • π ^ (j : ℕ) = 0 := by
    rw [hT, Finset.sum_filter_of_ne]
    · exact hsum
    · intro x _ hx h0; rw [h0, zero_smul] at hx; exact hx rfl
  rw [← Finset.add_sum_erase T _ h_arg_12278] at h_loc_15213
  have htop : v (g i0 • π ^ (i0 : ℕ)) ≠ ⊤ := by rw [exc_101]; exact WithTop.coe_ne_top
  have h_mem_588 := v.map_lt_sum htop hlt
  have := v.map_add_eq_of_lt_left h_mem_588
  rw [h_loc_15213, v.map_zero] at this
  exact htop this.symm

end valuation_subring_index_condition

end ValuedPolynomial_3

open Polynomial in
theorem valuation_intermediate_field_criterion : number_field_valuation_condition_26 := by
  intro κ K _ _ _ _ s hs hfin v π wed_100 p hp hpos
  have eva_108 : aeval s p ≠ 0 := ValuedPolynomial_3.aeval_ne_zero_of_transcendental hs hp.ne_zero
  obtain ⟨E, hE⟩ := WithTop.ne_top_iff_exists.mp (fun h => eva_108 ((v.top_iff).mp h))
  have hEpos : 0 < E := by rw [← hE] at hpos; exact_mod_cast hpos
  lift E to ℕ using hEpos.le with e
  have hli := ValuedPolynomial_3.coeff_zero_of_power_relation wed_100 hp e hE.symm (by exact_mod_cast hEpos)
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  rw [← hE]
  exact_mod_cast this


namespace ValuedPolynomial_3

open Polynomial residue_matrix_condition_6.G

theorem uniformizer_order_bound {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {s : K}
    (hs : Transcendental κ s) [FiniteDimensional (IntermediateField.adjoin κ {s}) K]
    {v : AddValuation K (WithTop ℤ)} {π : K}
    (wed_100 : uniformizer_condition_2 (κ := κ) s v π) (f : κ[X]) (hf : f ≠ 0) :
    v (aeval s f) ≤
      (((f.natDegree * Module.finrank (IntermediateField.adjoin κ {s}) K : ℕ) : ℤ) : WithTop ℤ) := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hf
  | unit u hu => rw [valuation_kernel_generator wed_100 u hu]; exact_mod_cast (Nat.zero_le _)
  | mul a i ha hi ih =>
    have hq : v (aeval s i) ≤
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ) := by
      rcases (valuation_aeval_nonneg wed_100 i).lt_or_eq with h | h
      · exact valuation_intermediate_field_criterion κ K s hs inferInstance v π wed_100 i hi h
      · rw [← h]; exact_mod_cast (Nat.zero_le _)
    have hdi : 1 ≤ i.natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hi)
    rw [map_mul, v.map_mul, natDegree_mul hi.ne_zero ha]
    refine le_trans (add_le_add hq (ih ha)) ?_
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    push_cast
    nlinarith

end ValuedPolynomial_3

end residue_matrix_condition_6.E
