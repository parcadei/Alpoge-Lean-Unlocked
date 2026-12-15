import P.SingleOneLeOne_M02721
import P.EvalUpLe_M62161
import P.BoundInf_M43649
import P.ListProductBoundEqSum_M01451
import P.BoundedAdjointLatticeOfIntertwining_M33973

noncomputable section

namespace ExplicitBounds_1.determinant_system_condition
open Ari_102 w_arith
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

variable {T : w_arith.FiniteVariableData} {s : RationalUltrascale} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem lattice_relation_eq_zero_of_le {𝔏 : Type} [Lattice 𝔏] [Con_101 𝔏] {a b : 𝔏} (hab : a ≤ b) :
    Con_101.rel a b = 0 := by
  simp [Con_101.rel, inf_eq_left.mpr hab]

private theorem AlmostSuperadditiveObservable.reindex_sigma_nonpos (L : AlmostSuperadditiveObservable T s m dp w ε)
    {r : w_arith.WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) {f : w_arith.Pad_200 T.ι T.V} (hf : f ∈
        r.pl)
    {S S' : L.carrier} (h : S ≤ S') : L.reindex_sigma r f S S' ≤ 0 := by
  simpa [lattice_relation_eq_zero_of_le h] using L.measure_bound_2 r hr f hf S S'

private theorem AdmissibleScaleParameters.one_le_log_norm_discr_sum (h : AdmissibleScaleParameters T s m) : 1 ≤ m := by
  refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
  have h1 := h.one_le_mul_level
  norm_num [h0] at h1

theorem AlmostSuperadditiveObservable.reindex_lattice_pair_atom (L : AlmostSuperadditiveObservable T s m dp w ε) (h : AdmissibleScaleParameters T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : w_arith.WeightedFiniteSupport T.ι T.V) (hr : r ∈ T.rules)
    (f : w_arith.Pad_200 T.ι T.V) (hf : f ∈ r.pl) :
    L.reindex_sigma r f (L.lattice_pair_element T true (.atom (.t r.z {f.ϖ} r.θ)))
      (L.lattice_pair_element T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w *
          ε := by
  have hm := h.one_le_log_norm_discr_sum
  have h_le_321 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : BoundedLatticePairs (residue_space T) := G.RationalUltrascale.M T.dep s
  set O : BoundedLatticePairs (residue_space T) := G.RationalUltrascale.Pol_101 T.dep s
  set Y : BoundedLatticePairs (residue_space T) := .atom (G.RationalUltrascale.mab_100 T.dep s ((r.z, true) : residue_index_type T) {f.ϖ}
      r.θ)
  set Y' : BoundedLatticePairs (residue_space T) := .atom (G.RationalUltrascale.mab_100 T.dep s (0 : residue_index_type T) {f.ϖ} (f.g +
      r.θ))
  have h_le_1240 : ((M ⊓ Y) ⊔ O).box_parametrization_principle
      (fun a => residue_space.BoundedAdjointLattice T m a ∧ residue_space.residue_fiber T (some r.z) a) :=
    residue_lattice_approximation_condition_holds T s m h r.z {f.ϖ} r.θ
      ((prime_residue_principle_1 T h.height_parameters T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have h_loc_7295 : ((M ⊓ Y') ⊔ O).box_parametrization_principle
      (fun a => residue_space.BoundedAdjointLattice T m a ∧ residue_space.residue_fiber T none a) :=
    residue_frame_extension_condition_holds T s m h (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
      ⟨((rule_product_bound_eq_sum_and_constraints T h.height_parameters r hr).2 f hf).2, h.height_parameters.zero⟩
  have h_ne_zero_1119 : matrix_list_prod_bound (M ⊓ Y) + matrix_list_prod_bound O ≤ 7 * m ^ 2 * 1 :=
    prime_residue_frame_condition_holds T s m h true (.atom (.t r.z {f.ϖ} r.θ))
  have h_loc_7349 : matrix_list_prod_bound M + matrix_list_prod_bound Y' + matrix_list_prod_bound O ≤ 7 * m ^ 2 * 1 :=
    prime_residue_frame_condition_holds T s m h false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  have card_order_ideal_le := L.bounded_frame_approximation_principle hε (some r.z) (M ⊓ Y) O h_le_1240.1 h_le_1240.2 (by omega)
  have card_order_ideal_pair_le := L.bounded_frame_approximation_principle hε none M Y' h_loc_7295.1.1 h_loc_7295.1.2 (by omega)
  have mab_100 : L.reindex_sigma r f (Y.eval L.value) (Y'.eval L.value) ≤ ε :=
    L.continuity r hr f hf
  have split := L.measure_le r hr f hf (M ⊓ Y) O
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have meet := L.measure_bound_eq r hr f hf M Y' (M.eval L.value ⊓ Y.eval L.value)
  have pairing_submodule_inclusion := L.auxiliary_measure_bound r hr f hf (M.eval L.value ⊓ Y.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value) (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have conjugate_lower_left_eq_zero := L.auxiliary_measure_bound r hr f hf (M.eval L.value ⊓ Y.eval L.value) (Y.eval L.value)
    (Y'.eval L.value)
  have h1 := L.reindex_sigma_nonpos hr hf (le_sup_right (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h2 := L.reindex_sigma_nonpos hr hf (le_sup_left (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h3 := L.reindex_sigma_nonpos hr hf
    (inf_le_left (a := M.eval L.value) (b := Y.eval L.value))
  have h4 := L.reindex_sigma_nonpos hr hf
    (inf_le_right (a := M.eval L.value) (b := Y.eval L.value))
  simp only [BoundedLatticePairs.eval_inf] at card_order_ideal_le split
  have h_le_7083 : ε ≤ w * ε := by nlinarith
  change L.reindex_sigma r f (M.eval L.value ⊓ Y.eval L.value ⊔ O.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value) ≤ 7 * w * ε
  linarith

theorem AlmostSuperadditiveObservable.reindex_sigma_lattice_pair (L : AlmostSuperadditiveObservable T s m dp w ε) (h : AdmissibleScaleParameters T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : w_arith.WeightedFiniteSupport T.ι T.V) (hr : r ∈ T.rules)
    (f : w_arith.Pad_200 T.ι T.V) (hf : f ∈ r.pl) :
    L.reindex_sigma r f (L.lattice_pair_element T true r.S) (L.lattice_pair_element T false (r.K T.o)) ≤
      dp r.z f.ϖ * (f.g * s.N) * (Con_101.rel (L.lattice_pair_element T true r.S) (L.lattice_pair_element
          T false f.P) +
        Con_101.rel (L.lattice_pair_element T true r.S) (L.lattice_pair_element T true (.atom (.t r.z
            {f.ϖ} r.θ)))) +
        10 * w * ε := by
  set S := L.lattice_pair_element T true r.S
  set K := L.lattice_pair_element T false (r.K T.o)
  set P := L.lattice_pair_element T false f.P
  set O := L.lattice_pair_element T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set t := L.lattice_pair_element T true (.atom (.t r.z {f.ϖ} r.θ))
  have hm := h.one_le_log_norm_discr_sum
  obtain ⟨h_loc_8850, h_arg_10605⟩ := (rule_product_bound_eq_sum_and_constraints T h.height_parameters r hr).2 f hf
  have h_le_5327 : matrix_list_prod_bound f.P ≤ T.k :=
    ((prime_residue_principle_1 T h.height_parameters T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hP := residue_frame_extension_condition_holds T s m h f.P h_loc_8850
  have hO := residue_frame_extension_condition_holds T s m h (.atom (.t T.o {f.ϖ} (f.g +
      r.θ)))
    ⟨h_arg_10605, h.height_parameters.zero⟩
  have log_height_le_of_size_bound : matrix_list_prod_bound (rescale_lattice_pairs T s false f.P) +
      matrix_list_prod_bound (rescale_lattice_pairs T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w :=
              by
    have h1 := prime_residue_frame_condition_holds T s m h false f.P
    have h2 := prime_residue_frame_condition_holds T s m h false (.atom (.t T.o {f.ϖ} (f.g +
        r.θ)))
    have h3 : 7 * m ^ 2 * matrix_list_prod_bound f.P ≤ 7 * m ^ 2 * m :=
      Nat.mul_le_mul_left _ (h_le_5327.trans h.jet_submodule_le)
    have h4 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    simp only [matrix_list_prod_bound] at h2
    nlinarith
  have h_le_263 : P ⊓ O ≤ K := (eval_atom_le_bound T s L.value r).2 f hf
  have e1 := L.auxiliary_measure_bound r hr f hf S (P ⊓ O) K
  have e2 := L.measure_bound_2 r hr f hf (P ⊓ O) K
  rw [lattice_relation_eq_zero_of_le h_le_263, mul_zero] at e2
  have spe_100 := L.measure_bound_eq r hr f hf (rescale_lattice_pairs T s false f.P)
    (rescale_lattice_pairs T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have finite_prime_condition_of_max_valuation_diff := L.auxiliary_measure_bound r hr f hf S t O
  have integral_polynomial_hypothesis_of_aux_conditions := L.measure_bound_2 r hr f hf S P
  have eval_zero_combination_eq_sq := L.measure_bound_2 r hr f hf S t
  have h_loc_14860 := L.reindex_lattice_pair_atom h hε hw r hr f hf
  have differential_control_of_integrality := L.bounded_frame_approximation_principle hε none _ _ hP hO log_height_le_of_size_bound
  change L.reindex_sigma r f S (P ⊓ O) ≤ L.reindex_sigma r f S P + L.reindex_sigma r f S O +
    L.input_output_data P O at spe_100
  change L.input_output_data P O ≤ 3 * w * ε at differential_control_of_integrality
  rw [mul_add]
  linarith

end ExplicitBounds_1.determinant_system_condition
