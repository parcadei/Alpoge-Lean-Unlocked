import P.UltrascaleBounds_M74046
import P.PrimeConditionChangePoint_M54083

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators)

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

section Partial
variable (K dep)

private def truncated_power_transform (u : ℤ) (c : FilteredNilpotentGenerators dep → ℕ) (v : residue_data K dep → ℤ) :
    residue_data K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (scaled_filtration_equivariant_le K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

private def shift_relation_witness (u : ℤ) (β : FilteredNilpotentGenerators dep) (i : ℕ) (v : residue_data K dep → ℤ) :
    residue_data K dep → ℤ :=
  Function.update v (scaled_filtration_equivariant_le K dep β (i + 1)) (v (scaled_filtration_equivariant_le K dep β (i + 1)) + u * v (scaled_filtration_equivariant_le K dep β i))

variable {K dep}

omit [Fintype ι] [DecidableEq ι] in
private theorem truncated_power_transform_zero (u : ℤ) : truncated_power_transform K dep u 0 = id := by
  funext v x
  cases x <;> simp [truncated_power_transform]

omit [Fintype ι] [DecidableEq ι] in
private theorem residue_transform_eq_truncated_geometric (u : ℤ) :
    truncated_power_transform K dep u (fun β => residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) = truncated_geometric_transform K dep τ u := by
  funext v x
  cases x <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem successor_index_left (β : FilteredNilpotentGenerators dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    scaled_filtration_equivariant_le K dep β (i + 1) = .inl (β, ⟨i, h⟩) :=
  scaled_filtration_succ_eq_inl (β, ⟨i, h⟩)

omit [Fintype ι] [DecidableEq ι] in
private theorem truncated_geometric_transform_apply (u : ℤ) (c : FilteredNilpotentGenerators dep → ℕ) (v : residue_data K dep → ℤ)
    (β : FilteredNilpotentGenerators dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    truncated_power_transform K dep u c v (scaled_filtration_equivariant_le K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (scaled_filtration_equivariant_le K dep β k) := by
  cases i with
  | zero => simp [truncated_power_transform, scaled_filtration_equivariant_le]
  | succ j =>
    rw [successor_index_left β (by omega)]
    simp [truncated_power_transform, hi]

omit [Fintype ι] in
private theorem scaled_filtration_exponent_comp (u : ℤ) (c : FilteredNilpotentGenerators dep → ℕ) (β : FilteredNilpotentGenerators dep)
    (hc : c β < K.Q ^ 13 + 1) :
    truncated_power_transform K dep u (c + Pi.single β 1) =
      shift_relation_witness K dep u β (c β) ∘ truncated_power_transform K dep u c := by
  funext v x
  have hr := successor_index_left (K := K) β hc
  simp only [Function.comp_apply, shift_relation_witness]
  by_cases hx : x = scaled_filtration_equivariant_le K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, truncated_geometric_transform_apply u c v β le_rfl hc.le, hr]
    simp only [truncated_power_transform, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show c β + 1 - k = c β - k + 1 by have := Finset.mem_range.mp hk; omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    rcases x with ⟨β', i'⟩ | x
    · have h_exists_120 : (i' : ℕ) + 1 ≤ (c + Pi.single β 1 : FilteredNilpotentGenerators dep → ℕ) β' ↔ (i' : ℕ) + 1 ≤ c β' := by
        by_cases hb : β' = β
        · subst hb
          have eva_108 : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [truncated_power_transform, h_exists_120]
    · rfl

private theorem residue_map_prime_condition (hs : BoundedGeneratorDepths K dep τ) {q : Nat.Primes}
    {Z : residue_data K dep → residue_measure} {pt : A.X q} {u : ℤ} {p δ : ℝ} (int_109 : ∀ α, Loc (Z α))
    (exists_square_parameter_configuration : ∀ (β : FilteredNilpotentGenerators dep) (i : ℕ), i + 1 ≤ residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) →
      residue_concentration_condition Z pt (shift_relation_witness K dep u β i) p δ) (N : ℕ) :
    ∀ c : FilteredNilpotentGenerators dep → ℕ, (∀ β, c β ≤ residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) → ∑ β, c β = N →
      residue_concentration_condition Z pt (truncated_power_transform K dep u c) (N * p) (N * δ) := by
  induction N with
  | zero =>
    intro c _ hsum
    obtain rfl : c = 0 := funext fun β => Finset.sum_eq_zero_iff.mp hsum β (Finset.mem_univ β)
    simpa [truncated_power_transform_zero] using prime_condition_id_zero
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra! szp_100
      simp [szp_100] at hsum
    set c₀ := Function.update c β (c β - 1)
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have h_loc_11045 : ∑ β', c₀ β' = N := by
      rw [hsplit] at hsum
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single'] using hsum
    have h_le_71 : ∀ β', c₀ β' ≤ residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simpa [c₀] using (Nat.sub_le _ _).trans (hle β')
      · simpa [c₀, hb] using hle β'
    have htop : c₀ β + 1 ≤ residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) := by
      have := hle β
      simp only [c₀, Function.update_self]
      omega
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (residue_index_bounds hs (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2.1
      omega
    have h_cont_63 := (ih c₀ h_le_71 h_loc_11045).comp int_109 (exists_square_parameter_configuration β (c₀ β) htop)
    rw [← scaled_filtration_exponent_comp u c₀ β hQ, ← hsplit] at h_cont_63
    rwa [Nat.cast_succ, add_one_mul, add_one_mul]

end Partial

theorem generator_depth_estimate (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) {q : Nat.Primes}
    {Z : residue_data K dep → residue_measure} {pt : A.X q} {u : ℤ} {p δ : ℝ} (int_109 : ∀ α, Loc (Z α))
    (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (exists_square_parameter_configuration : ∀ (β : FilteredNilpotentGenerators dep) (i : ℕ), i + 1 ≤ residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) → residue_concentration_condition Z pt
      (fun v => Function.update v (scaled_filtration_equivariant_le K dep β (i + 1))
        (v (scaled_filtration_equivariant_le K dep β (i + 1)) + u * v (scaled_filtration_equivariant_le K dep β i))) p δ) :
    residue_concentration_condition Z pt (truncated_geometric_transform K dep τ u) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ) := by
  have hN : ∑ β : FilteredNilpotentGenerators dep, residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) ≤ K.Q ^ 15 :=
    calc ∑ β : FilteredNilpotentGenerators dep, residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) ≤ ∑ _β : FilteredNilpotentGenerators dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (residue_index_bounds hs _).2.1
      _ = Fintype.card (prime_residue_space_1 K dep) := by simp [Fintype.card_prod]
      _ ≤ K.Q ^ 15 := (coordinate_card_bounds h hs).2.1
  have hN' : ((∑ β : FilteredNilpotentGenerators dep, residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have h_cont_63 := residue_map_prime_condition hs int_109 exists_square_parameter_configuration _ _ (fun _ => le_rfl) rfl
  rw [residue_transform_eq_truncated_geometric] at h_cont_63
  exact h_cont_63.mono (mul_le_mul_of_nonneg_right hN' hp) (mul_le_mul_of_nonneg_right hN' hδ)

end ExplicitBounds_1.RationalUltrascale
