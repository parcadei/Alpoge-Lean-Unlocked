module
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M82133
public import P.SumCharacterMap_M52599

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}
namespace DerivationEmbeddingInvariance
variable (S : DerivationEmbeddingInvariance D)

def exists_branched_fibers_and_pullback (γ : ℝ → ℝ≥0) (n : ℕ) (a : Fin n → ℝ≥0) : ReductionCompatible W n := fun E =>
  prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin n => a j • S.G γ n (j + 1) E

variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)}

theorem eq_zero_of_vanishes_on_real (γ : ℝ → ℝ≥0) (E : characteristic_locus → ZMod (p ^ n)) : S.exists_branched_fibers_and_pullback γ n 0 E = 0 :=
  finset_sum_character_eq_zero fun _ _ => MetricCone.zero_smul' _

theorem fiber_pullback_smul (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : characteristic_locus → ZMod (p ^ n)) :
    S.exists_branched_fibers_and_pullback γ n (t • a) E = t • S.exists_branched_fibers_and_pullback γ n a E := by
  rw [exists_branched_fibers_and_pullback, exists_branched_fibers_and_pullback, smul_finset_sum_character]
  exact finset_sum_character_congr_1 fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem cone_of_inseparable_residue_comparison (hγ : InseparableResidueComparison p γ) {j : ℕ} (hj : j ≤ n) (E : characteristic_locus → ZMod (p ^ n)) :
    Cone (S.exists_finite_bihomogeneous_relations n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem weight_bound_of_coeff_filtration (hγ : InseparableResidueComparison p γ) (t : ℝ≥0) (j : Fin n) (E : characteristic_locus → ZMod (p ^ n)) :
    Cone (S.exists_finite_bihomogeneous_relations n E) (t • S.G γ n (j + 1) E) :=
  .smul t (S.cone_of_inseparable_residue_comparison hγ j.2 E)

theorem smul_differential_mem_top (E : characteristic_locus → ZMod (p ^ n)) : Cone (S.exists_finite_bihomogeneous_relations n E) (witt_lift_matrix_condition W E) :=
  .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem shifted_point_mem_ball (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 E) (a : Fin n → ℝ≥0) :
    Cone (S.exists_finite_bihomogeneous_relations n E) (S.exists_branched_fibers_and_pullback γ n a E) :=
  (S.cone_additive_and_bounded hE).1.finset_sum_mem_cone fun j _ => S.weight_bound_of_coeff_filtration hγ (a j) j E

theorem pullback_preserves_addition (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 E) (a b : Fin n → ℝ≥0) :
    S.exists_branched_fibers_and_pullback γ n (a + b) E = S.exists_branched_fibers_and_pullback γ n a E ⊞₂ S.exists_branched_fibers_and_pullback γ n b E := by
  have flat := (S.cone_additive_and_bounded (n := n) hE).1
  have m := fun c j => S.weight_bound_of_coeff_filtration hγ c j E
  rw [exists_branched_fibers_and_pullback, exists_branched_fibers_and_pullback, exists_branched_fibers_and_pullback, ← flat.pair_finset_sum (fun j _ => m (a j) j) fun j _ => m (b j) j]
  refine finset_sum_character_congr_1 fun j _ => flat.ext (m _ j) (flat.box _ (m _ j) _ (m _ j)) fun z hz => ?_
  rw [flat.add _ (m _ j) _ (m _ j) z hz, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, Pi.add_apply,
    NNReal.coe_add, add_mul]

theorem pullback_of_single_support (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 E) {a : Fin n → ℝ≥0} (j : Fin n)
    (ha : ∀ j' ≠ j, a j' = 0) : S.exists_branched_fibers_and_pullback γ n a E = a j • S.G γ n (j + 1) E :=
  (S.cone_additive_and_bounded hE).1.sum_character_eq_single (Finset.mem_univ j) (S.weight_bound_of_coeff_filtration hγ _ j E) fun j' _ e => by
    rw [ha j' e, MetricCone.zero_smul']

theorem prime_pairing_eq_double_sum (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (hE : siegel_uniformization_1 E) (a b : Fin n → ℝ≥0) :
    matrix_family_bilinear_form (S.exists_branched_fibers_and_pullback γ n a E) (S.exists_branched_fibers_and_pullback γ' n b E) =
      ∑ j : Fin n, ∑ j' : Fin n, (a j : ℝ) * ((min (j : ℕ) j' + 1) * pri_101 p γ γ') * b j' := by
  rw [exists_branched_fibers_and_pullback, exists_branched_fibers_and_pullback, (S.cone_additive_and_bounded hE).1.exists_compatible_parameter_fibers (fun j _ => S.weight_bound_of_coeff_filtration hγ (a j) j E)
    fun j _ => S.weight_bound_of_coeff_filtration hγ' (b j) j E]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [bilinear_form_smul_left, matrix_family_bilinear_form_smul_right, S.gram γ γ' n _ _ E hγ hγ' j.2 j'.2 hE, Nat.succ_min_succ]
  push_cast
  ring

theorem profile_integral_eq_diagonal (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 E) (a : Fin n → ℝ≥0) :
    matrix_family_bilinear_form (S.exists_branched_fibers_and_pullback γ n a E) (witt_lift_matrix_condition W E) = number_field_zeta_condition.paired_integrals_eq_diagonal n (prime_profile_value p γ) a := by
  rw [matrix_family_pairing_comm, exists_branched_fibers_and_pullback, (S.cone_additive_and_bounded hE).1.sum_bilinear_form_le (S.smul_differential_mem_top E) fun j _ => S.weight_bound_of_coeff_filtration hγ (a j) j E,
    number_field_zeta_condition.paired_integrals_eq_diagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matrix_family_bilinear_form_smul_right, S.pairing_eq_index_mul hγ j.2 hE]
  push_cast
  ring

theorem equivariant_branched_fibers (hγ : InseparableResidueComparison p γ) (a : Fin n → ℝ≥0) : EquivariantFiltrationAssignment (S.exists_branched_fibers_and_pullback γ n a) where
  eqv g E hE := by
    rw [exists_branched_fibers_and_pullback, exists_branched_fibers_and_pullback, smul_finset_sum_character_1]
    exact finset_sum_character_congr_1 fun j _ => ((S.equivariant_filtration_of_le hγ j.2).eqv.smul (a j)) g E hE
  preserved_under_nonneg_shift E hE := ((S.cone_additive_and_bounded hE).2 _ (S.shifted_point_mem_ball hγ hE a)).1

theorem profile_scalar_invariant (hγ : InseparableResidueComparison p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : siegel_uniformization_1 E) :
    S.exists_branched_fibers_and_pullback γ n a (fun ω => β * E ω) = S.exists_branched_fibers_and_pullback γ n a E := by
  simp only [exists_branched_fibers_and_pullback]
  exact finset_sum_character_congr_1 fun j _ => by rw [S.unit_mul_invariant hγ j.2 β hE]

private theorem cone_sum_compatibility {E E' : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.exists_finite_bihomogeneous_relations n E) x) (hx' : Cone (S.exists_finite_bihomogeneous_relations n E) x') (hy : Cone (S.exists_finite_bihomogeneous_relations n E') y)
    (hy' : Cone (S.exists_finite_bihomogeneous_relations n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := uniform_pair_iff.1 hE
  have c := (S.cone_additive_and_bounded h₁).2
  have c' := (S.cone_additive_and_bounded h₂).2
  exact (polar_cone_of_indep ind (c x hx).1 (c x' hx').1 (c _ (hx.box hx')).1 (c x hx).2 (c x' hx').2
    (c' y hy).2 (c' y' hy').2).2.2.symm

private theorem homogeneous_circuit_transfer (hγ : InseparableResidueComparison p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : PrimeResidueMeasures.HomogeneousMonomialCircuit χ (S.exists_branched_fibers_and_pullback γ n a) (S.exists_branched_fibers_and_pullback γ n b))
    (s' : PrimeResidueMeasures.HomogeneousMonomialCircuit χ (S.exists_branched_fibers_and_pullback γ n a') (S.exists_branched_fibers_and_pullback γ n b')) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit χ (S.exists_branched_fibers_and_pullback γ n (a + a')) (S.exists_branched_fibers_and_pullback γ n (b + b')) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := uniform_pair_iff.1 hE
  have hs := PrimeResidueMeasures.uniformization_shear_1 hE χ
  have h₃ := (uniform_pair_iff.1 hs).1
  have m := fun {E : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 E) => S.shifted_point_mem_ball hγ h
  rw [S.pullback_preserves_addition hγ h₃ a a', S.pullback_preserves_addition hγ h₂ b b', S.pullback_preserves_addition hγ h₁ a a',
    S.cone_sum_compatibility hs (m h₃ a) (m h₃ a') (m h₂ b) (m h₂ b'),
    S.cone_sum_compatibility hE (m h₁ a) (m h₁ a') (m h₂ b) (m h₂ b'),
    s E E' hE, s' E E' hE]

theorem pullback_comparison (hγ : InseparableResidueComparison p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ m, number_field_zeta_condition.norm_kronecker_eq_mul a m ≤ number_field_zeta_condition.norm_kronecker_eq_mul b m) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit χ (S.exists_branched_fibers_and_pullback γ n a) (S.exists_branched_fibers_and_pullback γ n b) := by
  classical
  let P := fun (A B : Unit × Fin n → ℝ≥0) =>
    PrimeResidueMeasures.HomogeneousMonomialCircuit χ (S.exists_branched_fibers_and_pullback γ n fun j => A ((), j)) (S.exists_branched_fibers_and_pullback γ n fun j => B ((), j))
  have one : ∀ (j : Fin n) (t : ℝ≥0) E, siegel_uniformization_1 E →
      S.exists_branched_fibers_and_pullback γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
        t • S.G γ n (j + 1) E :=
    fun j t E hE => by
      rw [S.pullback_of_single_support hγ hE j fun k hk =>
          Pi.single_eq_of_ne (fun e => hk (congrArg Prod.snd e)) _,
        Pi.single_eq_same]
  exact PrimeResidueMeasures.coordinate_pair_induction (P := P) 0 (A := fun q => a q.2) (B := fun q => b q.2)
    (fun _ _ _ _ s s' => S.homogeneous_circuit_transfer hγ s s')
    (fun B E E' _ => by
      change S.exists_branched_fibers_and_pullback γ n 0 _ ⊞₂ _ = S.exists_branched_fibers_and_pullback γ n 0 _ ⊞₂ _
      rw [S.eq_zero_of_vanishes_on_real, S.eq_zero_of_vanishes_on_real])
    (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
    (fun _ j j' t h => by
      simpa using (((S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simp; omega)).mul χ).smul t).congr
        (one j t) (one j' t))
    fun _ m => hab m

theorem pullback_scaled_sum_comparison (hγ : InseparableResidueComparison p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    Le (S.exists_branched_fibers_and_pullback γ n a) fun E => (lam * ∑ j, a j) • witt_lift_matrix_condition W E := by
  classical
  rcases n with _ | n
  · intro E E' _
    rw [Subsingleton.elim a 0, S.eq_zero_of_vanishes_on_real, S.eq_zero_of_vanishes_on_real]
  set c := ∑ j, a j
  let b : Fin (n + 1) → ℝ≥0 := Pi.single (Fin.last n) c
  have hab : ∀ m, number_field_zeta_condition.norm_kronecker_eq_mul a m ≤ number_field_zeta_condition.norm_kronecker_eq_mul b m := fun m => by
    unfold number_field_zeta_condition.norm_kronecker_eq_mul
    rcases le_or_gt m n with hm | hm
    · rw [Finset.sum_eq_single (f := fun j : Fin (n + 1) => if m ≤ (j : ℕ) then b j else 0)
        (Fin.last n)
        (fun j _ hj => by simp [b, Pi.single_eq_of_ne hj]) (by simp)]
      simpa [b, hm] using Finset.sum_le_sum fun j _ => (by split_ifs <;> simp : _ ≤ a j)
    · exact (Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun h => absurd h (by omega)).trans_le
        zero_le
  have le₁ : Le (S.exists_branched_fibers_and_pullback γ (n + 1) a) fun E => c • S.G γ (n + 1) (n + 1) E :=
    PrimeResidueMeasures.monomial_circuit_one_iff_le.1 ((S.pullback_comparison hγ 1 hab).congr (fun _ _ => rfl) fun E hE => by
      rw [S.pullback_of_single_support hγ hE (Fin.last n) fun j hj => Pi.single_eq_of_ne hj _]
      simp [b])
  have equivariant_filtration_assignment_of_approx : EquivariantFiltrationAssignment fun E => c • S.G γ (n + 1) (n + 1) E :=
    ⟨(S.equivariant_filtration_of_le hγ le_rfl).eqv.smul c,
      fun E hE => ((S.cone_additive_and_bounded hE).2 _ (.smul c (S.cone_of_inseparable_residue_comparison hγ le_rfl E))).1⟩
  have hz : (fun E : characteristic_locus → ZMod (p ^ (n + 1)) => (lam * c) • witt_lift_matrix_condition W E) = fun E => c • lam • witt_lift_matrix_condition W E :=
    funext fun E => by rw [mul_comm, mul_smul]
  rw [hz]
  exact PrimeLocalAnalysis.Le.trans (S.equivariant_branched_fibers hγ a).eqv equivariant_filtration_assignment_of_approx ((valuation_assignment_equivariant.smul lam).smul c) le₁
    (PrimeResidueMeasures.monomial_circuit_one_iff_le.1 ((PrimeResidueMeasures.monomial_circuit_one_iff_le.2 (S.le_smul_of_weight_le hγ le le_rfl)).smul c))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem measurable_bounded_low (hγ : InseparableResidueComparison p γ) (j i : ℕ) : measurable_bounded_on_fundamental_interval p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, InseparableResidueComparison.exists_bounded_local_ideal_expansion.1]

theorem residue_profile_matrix_pairing (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bounded_on_fundamental_interval p (δ i)) ∧
      SquareCornerBounds (invariant_form_matrix W n E) (S.exists_branched_fibers_and_pullback γ n a E) (residue_profile_mem D n δ E) := by
  let R := fun x y : W.M.F => ∃ j ≤ n, x = S.G γ n j E ∧ y = residue_profile_mem D n (low γ j) E
  obtain ⟨E', -, ind⟩ := exists_independent_subset_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.periodic_relation_of_coefficients ind.symm
  obtain ⟨adj_100, -, -, the_104, -⟩ := compatible_pair_and_cone_bounds (D := D) hE hB
  have G : CompatiblePairingCone (invariant_form_matrix W n E) (filtered_generator_reduction W n B E) (PrimeResidueMeasures.residue_lift_set D E) R := by
    refine ⟨adj_100, PrimeResidueMeasures.residue_lift_pairing_cone hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact the_104 δ hδ
    · rintro x y ⟨j, -, -, rfl⟩
      exact ⟨_, measurable_bounded_low hγ j, rfl⟩
    · rintro x y ⟨j, hj, rfl, rfl⟩
      exact S.square_corner_bounds_of_inseparable hγ hj hE
    · rintro x y x' y' ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      have term : ∀ i, ∫ μ, (low γ j i μ * low γ j' i μ : ℝ) ∂rea_101 p =
          if i < min j j' then pri_101 p γ γ else 0 := fun i => by
        by_cases h : i < j <;> by_cases h' : i < j' <;> simp [low, h, h', pri_101, lt_min_iff]
      rw [(residue_profile_add_smul (measurable_bounded_low hγ j) (measurable_bounded_low hγ j') 1 hE).2.2,
        D.measure_eq_real_line (by have := S.meromorphic_data; omega),
        Finset.sum_congr rfl fun i _ => term i,
        ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi =>
          ite_eq_right (Finset.mem_range.not.1 hi),
        Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span R (S.exists_branched_fibers_and_pullback γ n a E)
      (prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin n => a j • residue_profile_mem D n (low γ (j + 1)) E) :=
    Span.prime_power_fiber_scaling_finset_sum fun j _ => .smul _ (.gen ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.matrix_image_mem span
  exact ⟨δ, hδ, e ▸ G.corner_bounds_of_span span⟩

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
