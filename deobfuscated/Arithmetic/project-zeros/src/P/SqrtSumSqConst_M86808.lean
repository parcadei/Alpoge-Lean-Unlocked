module

public import P.SiegelBoxScaleBound_M66101
public import P.ResidueProfileOfLargeModulus_M44702
public import P.ModularRootArrayBound_M89714
public import P.RationalBoxApproximation_M51188
public import P.ExistsBoundAfterMatrixMap_M59365

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights.ResidueRepresentatives_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem sqrt_sum_sq_const (N M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) = a * Real.sqrt ((M * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (a ^ 2 * M) = a ^ 2 * ((M * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem sqrt_sum_const_sq_3 (τ : Type) [Fintype τ] {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _α : τ, a ^ 2) = a * Real.sqrt (Fintype.card τ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg a), Real.sqrt_sq ha, mul_comm]

theorem dyadic_box_approximation_bound {w : FlatUltrafilterModel} {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
    {P : τ → RootEnumerationCertificate} {e : ℕ} {D R o ε : ℝ} (N : ℕ) (s : RationalBoxApproximation w sc h η P (fun _ => 2 ^ e) D R o ε) (hε0 : 0 ≤ ε)
    (hq : Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.InvariantPairApproximation sc Q ((P α).concatenate_intervals h η)))
    (J : ∀ α, w.InvariantPairApproximation sc (2 ^ e) ((P α).concatenate_intervals h η)) (X : characteristic_locus → ∀ _k : τ × Fin N, ZMod (2 ^ e)) (hX : siegel_uniformization_1 X) :
    dist ((FiniteResidues_1.invariant_siegel_power N s.y).Y X) (w.invariant_pair_value N J fun k ω => X ω k) ≤
      (ε + 2 / sc.T) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by
  have adj_101 : 0 ≤ 2 / sc.T := div_nonneg (by norm_num) (by linarith [sc.hundred_le_thirtieth_power])
  have h_cont_47 : SquareCornerBounds (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)
      (2 / sc.T * Real.sqrt (Fintype.card τ)) := by
    have := SquareCornerBounds.wei_100 fun α => (FiniteScaleEstimates.residue_profile_of_large_modulus hT hq (hQ α) (s.ζ α) (J α)).2
    rwa [sqrt_sum_const_sq_3 τ adj_101] at this
  let V : characteristic_locus → Fin N → ∀ α : τ, ZMod (2 ^ e) := fun o i α => X o (α, i)
  have hV : siegel_uniformization_1 V :=
    uniformization_comp_1 (box_slices_padic_condition N (q := fun _ : τ => 2 ^ e)) _
      (uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (FiniteResidues_1.swap_residue_indices N τ (2 ^ e))) X hX)
  have h1 : dist ((Inv_100.wei_100 fun _ : Fin N => s.y).Y V)
      ((Inv_100.wei_100 fun _ : Fin N => Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (ε * Real.sqrt (Fintype.card τ)) ^ 2) :=
    SquareCornerBounds.wei_100 (fun _ : Fin N => s.mab_100) V hV
  have h2 : dist ((Inv_100.wei_100 fun _ : Fin N => Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y V)
      ((Inv_100.wei_100 fun _ : Fin N => Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (2 / sc.T * Real.sqrt (Fintype.card τ)) ^ 2) :=
    SquareCornerBounds.wei_100 (fun _ : Fin N => h_cont_47) V hV
  have h3 := CutOutInWeight_1.specialization_growth_condition_1.WeightResidueSets.modular_root_array_bound (q := fun _ : τ => 2 ^ e) N J X hX
  rw [sqrt_sum_sq_const N _ hε0] at h1
  rw [sqrt_sum_sq_const N _ adj_101] at h2
  change dist ((Inv_100.wei_100 fun _ : Fin N => s.y).Y V) _ ≤ _
  rw [← h3]
  have ht := dist_triangle ((Inv_100.wei_100 fun _ : Fin N => s.y).Y V)
    ((Inv_100.wei_100 fun _ : Fin N => Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y V)
    ((Inv_100.wei_100 fun _ : Fin N => Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y V)
  rw [dist_comm ((Inv_100.wei_100 fun _ : Fin N => Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y V)] at ht
  have e' : (ε + 2 / sc.T) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) =
      ε * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) + 2 / sc.T * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by ring
  rw [e']
  exact ht.trans (add_le_add h1 h2)

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights.ResidueRepresentatives_1
