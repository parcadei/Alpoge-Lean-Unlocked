module
public import P.IdealBoundOfNormAndFactorization_M48077

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
open w_arith.V.is_adapted_family NumberField Module AbcStatement_1
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

namespace number_field_ideal_divisibility_condition

theorem height_sum_le_add_card (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {F ι : Type} [Field F] [NumberField F] (s : Finset ι) (y : ι → 𝓞 F)
    {B : ℝ} (hB : 0 ≤ B) (hy : ∀ i ∈ s, lie_hom_of_commutator (y i) ≤ B) : lie_hom_of_commutator (∑ i ∈ s, y i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((exists_bihomogeneous_coordinates F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, derivation_finset_prod, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have log_height_add_le_of_finrank_le := ((exists_bihomogeneous_coordinates F).2 (y a) (∑ i ∈ s, y i)).2.1
    have hya := hy a (Finset.mem_insert_self a s)
    have hs := ih fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have hcard : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have hmax : max (lie_hom_of_commutator (y a)) (lie_hom_of_commutator (∑ i ∈ s, y i)) ≤ B + s.card := max_le_iff.2 ⟨by linarith, hs⟩
    push_cast
    linarith

theorem exists_kernel_relation {R φ : Type} [CommRing R] [Fintype φ] {L₀ x : R} {L : φ → R}
    (hx : x ∈ Ideal.span (insert L₀ (Set.range L))) : ∃ (a : φ → R) (b : R), x = ∑ f, a f * L f + b * L₀ := by
  obtain ⟨b, z, hz, rfl⟩ := Ideal.mem_span_insert.1 hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
  exact ⟨a, b, add_comm _ _⟩

theorem dvd_int_norm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  have h := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 F) x
  rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at h

end number_field_ideal_divisibility_condition

open number_field_ideal_divisibility_condition in
theorem ideal_divisibility_1 : number_field_ideal_divisibility_condition := by
  intro exists_bihomogeneous_coordinates residue d φ _
  obtain ⟨C, hC⟩ := residue d
  refine ⟨2 * (d : ℝ) + max C 0 + Fintype.card φ + 3, ?_⟩
  intro F _ _ hd L₀ L x H h_lt_952 h_loc_20087 h_arg_6809 h_le_1965 hxH hx
  have hD1 : 1 ≤ number_field_log_bound F := (exists_bihomogeneous_coordinates F).1
  have hH : 1 ≤ H := hD1.trans h_loc_20087
  obtain ⟨a, b, hab⟩ := exists_kernel_relation hx
  have hm : Algebra.norm ℤ L₀ ≠ 0 := Algebra.norm_ne_zero_iff.2 h_lt_952
  obtain ⟨c, hc⟩ := dvd_int_norm L₀
  choose r hr using fun f => hC F hd (a f) (Algebra.norm ℤ L₀) hm
  choose h hh using fun f => (hr f).1
  have ha : ∀ f, a f = r f + L₀ * c * h f := fun f => by
    rw [← hc, ← hh f]
    ring
  have hsum : ∑ f, L₀ * c * h f * L f = c * (∑ f, h f * L f) * L₀ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have heq : x = ∑ f, r f * L f + (b + c * ∑ f, h f * L f) * L₀ := by
    rw [hab]
    simp only [ha, add_mul, Finset.sum_add_distrib]
    rw [hsum]
    ring
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have analytic_geometry : 0 ≤ max C 0 := le_max_right _ _
  have hcard : (0 : ℝ) ≤ Fintype.card φ := Nat.cast_nonneg _
  have mul_map_div_of_fixed : derivation_finset_prod (Algebra.norm ℤ L₀) ≤ d * H := by
    have := ((exists_bihomogeneous_coordinates F).2 L₀ 0).2.2.2.2.2.2.1
    rw [hd] at this
    exact this.trans (mul_le_mul_of_nonneg_left h_arg_6809 has_matrix_derivative_at_ratio)
  have hCD : C * number_field_log_bound F ≤ max C 0 * H :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith)).trans (mul_le_mul_of_nonneg_left h_loc_20087 analytic_geometry)
  have hr' : ∀ f, lie_hom_of_commutator (r f) ≤ (d + max C 0) * H := fun f => by
    have := (hr f).2
    nlinarith
  have hK : (d + max C 0) * H ≤ (2 * (d : ℝ) + max C 0 + Fintype.card φ + 3) * H := by
    nlinarith
  refine ⟨r, b + c * ∑ f, h f * L f, heq, fun f => (hr' f).trans hK, ?_⟩
  set μ := b + c * ∑ f, h f * L f
  have hμ : μ * L₀ = x + -∑ f, r f * L f := by
    rw [heq]
    ring
  have h_loc_5629 : ∀ f ∈ Finset.univ, lie_hom_of_commutator (r f * L f) ≤ (d + max C 0 + 1) * H := fun f _ => by
    have := ((exists_bihomogeneous_coordinates F).2 (r f) (L f)).1
    have := hr' f
    have := h_le_1965 f
    nlinarith
  have hS := height_sum_le_add_card exists_bihomogeneous_coordinates Finset.univ (fun f => r f * L f) (by nlinarith) h_loc_5629
  rw [Finset.card_univ] at hS
  have hneg := ((exists_bihomogeneous_coordinates F).2 (∑ f, r f * L f) 0).2.2.1
  have log_height_add_le_of_finrank_le := ((exists_bihomogeneous_coordinates F).2 x (-∑ f, r f * L f)).2.1
  have height_ratio_le := ((exists_bihomogeneous_coordinates F).2 μ L₀).2.2.2.2.1 h_lt_952
  have h_ne_zero_556 := ((exists_bihomogeneous_coordinates F).2 L₀ 0).2.2.2.1
  rw [hd] at height_ratio_le
  rw [hμ] at height_ratio_le
  have hmax : max (lie_hom_of_commutator x) (lie_hom_of_commutator (-∑ f, r f * L f)) ≤ (d + max C 0 + 1) * H + Fintype.card φ :=
    max_le_iff.2 ⟨by nlinarith, by linarith⟩
  have h_le_6417 : ((d : ℝ) - 1) * lie_hom_of_commutator L₀ ≤ d * H := by nlinarith
  nlinarith

end w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
