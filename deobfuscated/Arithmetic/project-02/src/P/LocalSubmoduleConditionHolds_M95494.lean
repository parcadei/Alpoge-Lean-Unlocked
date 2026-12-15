import P.DistLeOfRareResidueError_M67198
import P.EquivariantRankOfAction_M56570

namespace w_arith.AllDegreesForm_1
open Ari_102

theorem finite_rank_ratio_multiplier (A : DenseRationalPlaceSystem) (P : Nat.Primes) :
    ∃ r : ResidueFieldSpecialization A.toNormalizedMeasureAction (A.prime_measure_data_1 P) (prime_field_alg_closure P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (prime_field_alg_closure P)) (S : A.M.Sub ι),
      Fin_101.eta_100 (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) = Fin_101.eta_100 (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := uniform_matrix_image_rank_bound (K' := prime_field_alg_closure P) (restrict_specialization (ZMod P) (prime_specialization A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def prime_field_specialization_2 (A : DenseRationalPlaceSystem) (P : Nat.Primes) : ResidueFieldSpecialization A.toNormalizedMeasureAction (A.prime_measure_data_1 P) (prime_field_alg_closure P) :=
  (finite_rank_ratio_multiplier A P).choose

noncomputable def _root_.Ari_102.DenseRationalPlaceSystem.transfer_subspace_degree (A : DenseRationalPlaceSystem) : DenseRationalPlaceSystem :=
  { A with
    res := fun P => (prime_field_specialization_2 A P).res
    red := fun P => (prime_field_specialization_2 A P).red
    eventually_exists_bounded_ratio_multiplier_1 := fun P => (prime_field_specialization_2 A P).eventually_exists_bounded_ratio_multiplier_1
    residue_mem_adjoin := fun P => (prime_field_specialization_2 A P).residue_mem_adjoin
    specialize_action := fun P => (prime_field_specialization_2 A P).specialize_action
    scalar_extension_subspace_comparison := fun P => (prime_field_specialization_2 A P).scalar_extension_subspace_comparison
    relation_bound_map_int_matrix := fun P => (prime_field_specialization_2 A P).relation_bound_map_int_matrix }

theorem dense_ratio_rational (A : DenseRationalPlaceSystem) : dense_rational_place_system_condition A.transfer_subspace_degree :=
  fun P _ _ _ _ t S => (finite_rank_ratio_multiplier A P).choose_spec t S

def _root_.Ari_102.SubspaceDegree.transfer_subspace_degree {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) : SubspaceDegree A.transfer_subspace_degree :=
  { d with }

theorem local_submodule_condition_holds : local_submodule_condition_1 := fun ⟨A⟩ => ⟨A.transfer_subspace_degree, dense_ratio_rational A⟩

end w_arith.AllDegreesForm_1
