module
public import P.ExistsRightInverseMinorBound_M08549
public import P.LiftSumIdentity_M08314
public import P.ExistsSubsetShiftOfNormLe_M51643
public import P.AdmissiblePairErrorLeInv_M99184
public import P.ExistsIdealRepresentatives_M64739
public import P.ExistsUniformArithmeticBound_M40152
public import P.RareResidueRayComposition_M85725
public import P.TranslationInvariantCoordinateLaw_M85718
public import P.UniformizationRowSum_M31066
public import P.DifferentialCoverTransform_M59972

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace NumberFieldResidues

theorem measure_finset_union_le_sum {ι : Type} (s : Finset ι) (A : ι → characteristic_locus → Prop) :
    thi_100 (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, thi_100 (A k) := by
  unfold thi_100
  have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
    ext ω
    simp
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le _ _

theorem local_comp {Γ Δ : Type} {V : characteristic_locus → Γ} (hV : Loc V) (f : Γ → Δ) : Loc fun ω => f (V ω) := by
  obtain ⟨I, hI⟩ := hV
  exact ⟨I, fun x y h => congrArg f (hI h)⟩

end NumberFieldResidues

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace IntegralBasisPrimeParameters
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

theorem exists_flat_measure_of_even_prime_power {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A : ℝ} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.loc_100, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ (g : ℕ → residue_coordinate_space) (Y : ℕ → characteristic_locus → mem_of_coordinate_extension D N₀),
      (∀ j < G.N, (∀ k < G.n, prime_power_lift_condition_reindex (g j) (G.X k) = fun ω => translate_coordinates b (G.X k ω) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω))) ∧
        prime_power_lift_condition_reindex (g j) G.Z = G.hypersurface_coefficient_family j) ∧
      siegel_uniformization_1 (fun ω (j : Fin G.N) => Y j ω) ∧
      ∀ j < G.N, thi_100 (fun ω => prime_power_lift_condition_reindex (g j) (fun ω => basis_coordinates_mod b N₀ (G.exi_138 0 ω)) ω ≠ Y j ω) ≤
        (G.n : ℝ) / G.u + G.N * c ^ 2 * A * N₀ / G.M 0 := by
  have hg : ∀ j : ℕ, ∃ g : residue_coordinate_space, j < G.N →
      (∀ k < G.n, prime_power_lift_condition_reindex g (G.X k) = fun ω => translate_coordinates b (G.X k ω) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω))) ∧
        prime_power_lift_condition_reindex g G.Z = G.hypersurface_coefficient_family j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := NumberFieldResidues.exists_subset_shift_of_norm_le G hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  obtain ⟨rep, hrep⟩ := NumberFieldResidues.exists_ideal_representatives G hN₀ hA hnorm
  have hc1 : (1 : ℝ) ≤ c := G.law.one_le
  have h_loc_24499 : (0 : ℝ) ≤ c * A * N₀ := by positivity
  set B : ℕ := ⌊c * A * N₀⌋₊ with h_arg_4920
  have h_loc_17333 : ∀ r, basis_coordinate_size b (rep r) ≤ B := fun r => Nat.le_floor (hrep r).2.2
  set T : characteristic_locus → (Fin G.N → mem_of_coordinate_extension D (G.M 0)) := fun ω j => NumberFieldResidues.top G j ω with hT
  have hloc : Loc T := by
    choose I hI using fun j : Fin G.N => (NumberFieldResidues.rare_residue_ray_composition G j.2).1
    refine ⟨Finset.univ.biUnion I, fun x y h => funext fun j => hI j fun i hi => h i ?_⟩
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
  set κ : (Fin G.N → mem_of_coordinate_extension D (G.M 0)) → (Fin G.N → mem_of_coordinate_extension D N₀) := fun a j => basis_coordinates_mod b N₀ (exists_uniform_adjoint_residual_bound b (a j)) with hκ
  set τ : ℝ := G.N * (Fintype.card D * B / G.M 0) with h_arg_5288
  set t : (Fin G.N → mem_of_coordinate_extension D N₀) → (Fin G.N → mem_of_coordinate_extension D (G.M 0)) := fun i j => basis_coordinates_mod b (G.M 0) (rep (i j)) with h_arg_10601
  have h_loc_1740 : ∀ (j : Fin G.N) (x : 𝓞 L), basis_coordinate_size b x ≤ B →
      thi_100 (fun ω => exists_uniform_adjoint_residual_bound b (translate_coordinates b (NumberFieldResidues.top G j ω) x) ≠ exists_uniform_adjoint_residual_bound b (NumberFieldResidues.top G j ω) + x) ≤
        Fintype.card D * B / G.M 0 := by
    intro j x hx
    have hU := NumberFieldResidues.rare_residue_ray_composition G j.2
    have hi : Indep (NumberFieldResidues.top G j) (fun _ : characteristic_locus => x) :=
      (ResidueSums.indep_const_of_loc hU.1).mono (fun _ _ h => h) (fun _ _ _ => rfl)
    exact modular_shift_error_bound b hU hi (fun _ => hx)
  have hinv : ∀ (i : Fin G.N → mem_of_coordinate_extension D N₀) (S : Set ((Fin G.N → mem_of_coordinate_extension D (G.M 0)) × Unit)),
      thi_100 (fun ω => (T ω, ()) ∈ S) = thi_100 (fun ω => (((T ω, ()) : _ × Unit).1 + t i, ((T ω, ()) : _ × Unit).2) ∈ S) :=
    fun i S => NumberFieldResidues.top_coordinate_event_eq G (t := fun j => rep (i j)) (fun j => (hrep _).1) {a | (a, ()) ∈ S}
  have h_loc_15855 : ∀ i : Fin G.N → mem_of_coordinate_extension D N₀,
      thi_100 (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤ τ := by
    intro i
    have h1 : thi_100 (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤
        thi_100 (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin G.N)),
          exists_uniform_adjoint_residual_bound b (translate_coordinates b (NumberFieldResidues.top G j ω) (rep (i j))) ≠ exists_uniform_adjoint_residual_bound b (NumberFieldResidues.top G j ω) + rep (i j)) := by
      refine ResidueSums.event_functional_mono fun ω eva_108 => ?_
      by_contra hno
      push_neg at hno
      apply eva_108
      funext j
      show basis_coordinates_mod b N₀ (exists_uniform_adjoint_residual_bound b (translate_coordinates b (NumberFieldResidues.top G j ω) (rep (i j)))) =
        basis_coordinates_mod b N₀ (exists_uniform_adjoint_residual_bound b (NumberFieldResidues.top G j ω)) + i j
      rw [hno j (Finset.mem_univ _), basis_coordinates_mod_add, (hrep _).2.1]
    refine h1.trans ((NumberFieldResidues.measure_finset_union_le_sum _ _).trans ?_)
    calc ∑ j ∈ (Finset.univ : Finset (Fin G.N)), thi_100 (fun ω =>
          exists_uniform_adjoint_residual_bound b (translate_coordinates b (NumberFieldResidues.top G j ω) (rep (i j))) ≠ exists_uniform_adjoint_residual_bound b (NumberFieldResidues.top G j ω) + rep (i j))
        ≤ ∑ _j ∈ (Finset.univ : Finset (Fin G.N)), (Fintype.card D * B / G.M 0 : ℝ) :=
          Finset.sum_le_sum fun j _ => h_loc_1740 j _ (h_loc_17333 _)
      _ = τ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hτ : (∑ i, thi_100 (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
      κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i)) / Fintype.card (Fin G.N → mem_of_coordinate_extension D N₀) ≤ τ := by
    have hpos : (0 : ℝ) < Fintype.card (Fin G.N → mem_of_coordinate_extension D N₀) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hpos]
    calc (∑ i, thi_100 (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
          κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i))
        ≤ ∑ _i : Fin G.N → mem_of_coordinate_extension D N₀, τ := Finset.sum_le_sum fun i _ => h_loc_15855 i
      _ = τ * Fintype.card (Fin G.N → mem_of_coordinate_extension D N₀) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have eval2_smul_of_is_homogeneous := translation_invariant_coordinate_law (fun ω => (T ω, ())) (NumberFieldResidues.local_comp hloc fun a => (a, ())) t hinv κ
    (Equiv.refl _) hτ
  obtain ⟨E, hE, -, h_le_6567⟩ := ResidueSums.exists_exceptional_set_of_average_bound (Z := fun _ : characteristic_locus => ()) (V := fun ω => κ (T ω))
    (ResidueSums.loc_const ()) (NumberFieldResidues.local_comp hloc κ) (τ := τ) (by
      intro S
      have h := le_trans (le_abs_self _) (eval2_smul_of_is_homogeneous {p | (p.2, p.1) ∈ S})
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
      have e1 : thi_100 (fun ω => ((), κ (T ω)) ∈ S) =
          thi_100 (fun ω => (κ ((T ω, ()) : _ × Unit).1, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      have e2 : (∑ x : Fin G.N → mem_of_coordinate_extension D N₀, thi_100 (fun ω => ((), x) ∈ S)) =
          ∑ x : Fin G.N → mem_of_coordinate_extension D N₀, thi_100 (fun ω => (x, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      rw [e1, e2]
      linarith)
  refine ⟨g, fun j ω => if h : j < G.N then E ω ⟨j, h⟩ else 0, fun j hj => hg j hj, ?_, ?_⟩
  · convert hE using 1
    funext ω j
    simp only [dif_pos j.2]
  · intro j hj
    have hbound : thi_100 (fun ω => prime_power_lift_condition_reindex (g j) (fun ω => basis_coordinates_mod b N₀ (G.exi_138 0 ω)) ω ≠
        (if h : j < G.N then E ω ⟨j, h⟩ else 0)) ≤
        thi_100 (fun ω => ∃ k ∈ Finset.range G.n, exists_uniform_adjoint_residual_bound b (translate_coordinates b (G.X k ω) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω))) ≠
          exists_uniform_adjoint_residual_bound b (G.X k ω) + G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω)) + thi_100 (fun ω => E ω ≠ κ (T ω)) := by
      refine ResidueSums.measure_le_add_of_cover fun ω hW hC => ?_
      push_neg at hW hC
      rw [dif_pos hj, hC]
      have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * exists_uniform_adjoint_residual_bound b (G.X k ((g j).1.symm ω)) =
          (G.s : 𝓞 L) ^ k * exists_uniform_adjoint_residual_bound b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω) := by
        intro k hk
        have h1 : G.X k ((g j).1.symm ω) = translate_coordinates b (G.X k ω) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω)) :=
          congrFun ((hg j hj).1 k (Finset.mem_range.1 hk)) ω
        rw [h1, hW k hk]
        ring
      have int_109 : G.Z ((g j).1.symm ω) = G.hypersurface_coefficient_family j ω := congrFun (hg j hj).2 ω
      have hsum : NumberFieldResidues.lam G ((g j).1.symm ω) + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.Z ((g j).1.symm ω)) =
          NumberFieldResidues.lam G ω + G.loc_100 * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω) + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.hypersurface_coefficient_family j ω) := by
        unfold NumberFieldResidues.lam
        rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, int_109]
        unfold IntegralBasisPrimeParameters.loc_100
        rw [Finset.sum_mul]
      rw [not_ne_iff]
      show basis_coordinates_mod b N₀ (G.exi_138 0 ((g j).1.symm ω)) = basis_coordinates_mod b N₀ (exists_uniform_adjoint_residual_bound b (NumberFieldResidues.top G j ω))
      rw [NumberFieldResidues.lift_sum_identity G, hsum]
      rfl
    refine hbound.trans (add_le_add ?_ ?_)
    · refine (NumberFieldResidues.measure_finset_union_le_sum _ _).trans ?_
      calc ∑ k ∈ Finset.range G.n, thi_100 (fun ω => exists_uniform_adjoint_residual_bound b (translate_coordinates b (G.X k ω) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω))) ≠
            exists_uniform_adjoint_residual_bound b (G.X k ω) + G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω))
          ≤ ∑ _k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
            Finset.sum_le_sum fun k hk => NumberFieldResidues.admissible_pair_error_le_inv G hj (Finset.mem_range.1 hk)
        _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    · refine h_le_6567.trans ?_
      have hM : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
      have hd : (Fintype.card D : ℝ) ≤ c := G.law.card_le
      have hB : (B : ℝ) ≤ c * A * N₀ := Nat.floor_le h_loc_24499
      have h_loc_15222 : (Fintype.card D : ℝ) * B ≤ c ^ 2 * A * N₀ := by
        calc (Fintype.card D : ℝ) * B ≤ c * (c * A * N₀) :=
              mul_le_mul hd hB (Nat.cast_nonneg _) (by linarith)
          _ = c ^ 2 * A * N₀ := by ring
      calc τ = G.N * ((Fintype.card D : ℝ) * B) / G.M 0 := by rw [h_arg_5288]; ring
        _ ≤ G.N * (c ^ 2 * A * N₀) / G.M 0 := by gcongr
        _ = G.N * c ^ 2 * A * N₀ / G.M 0 := by ring

end IntegralBasisPrimeParameters
end com_125.Field
