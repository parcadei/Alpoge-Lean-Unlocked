module
public import P.PairedBoundsOfIterateLe_M82058

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace has_elimination_polynomial
open MvPolynomial TrivSqZeroExt prime_ring_polynomial_factorization_condition
variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]

def dual_number_lift (D : Derivation k L L) : DualNumber L →ₐ[k] DualNumber (DualNumber L) :=
  derivation_of_leibniz_2 (AlgHom.id k _) (fun u => inl (D u.fst) + inr (D u.snd)) (fun a b => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp [D.leibniz, smul_eq_mul] <;> ring) (fun c => by ext <;> simp [algebraMap_eq_inl'])

def polynomial_bound_of_degree_le (D' : Derivation k L L) : DualNumber L →ₐ[k] DualNumber (DualNumber L) :=
  derivation_of_leibniz_2 ((derivation_to_dual_numbers_1 D').comp (fstHom k L L)) (fun u => derivation_to_dual_numbers_1 D' u.snd) (fun a b => by simp)
    (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem dual_derivation_comp_inl (D : Derivation k L L) :
    (dual_number_lift D).comp (inlAlgHom k L L) = (paired_bounds_of_iterate_le L).comp (derivation_to_dual_numbers_1 D) :=
  AlgHom.ext fun t => by ext <;> simp [dual_number_lift, dual_number_bound, derivation_lift_apply, derivation_to_dual_numbers_apply]

theorem lifted_derivation_comp_inl (D' : Derivation k L L) :
    (polynomial_bound_of_degree_le D').comp (inlAlgHom k L L) = (inlAlgHom k (DualNumber L) (DualNumber L)).comp (derivation_to_dual_numbers_1 D') :=
  AlgHom.ext fun t => by ext <;> simp [polynomial_bound_of_degree_le, derivation_lift_apply, derivation_to_dual_numbers_apply]

theorem dual_number_inclusions_commute :
    (inlAlgHom k (DualNumber L) (DualNumber L)).comp (inlAlgHom k L L) = (paired_bounds_of_iterate_le L).comp (inlAlgHom k L L) :=
  AlgHom.ext fun t => by ext <;> simp [dual_number_bound]

end has_elimination_polynomial

open MvPolynomial TrivSqZeroExt prime_ring_polynomial_factorization_condition has_elimination_polynomial in
theorem has_elimination_polynomial_holds : has_elimination_polynomial := by
  intro k _ r ι ρ T o e c h0 ht hc L _ _ b x hb hxb h_lt_1343 a D D'
  obtain ⟨P, hP⟩ := T.exists_etale_solution hb hxb h_lt_1343
  have homogeneous_component_mem_move : ∀ D : Derivation k L L, T.EtaleSolution (T.map (derivation_to_dual_numbers_1 D) P - T.map (inlAlgHom k L L) P) o
      fun a => inl (algebraMap k L (e a)) + inr (∑ l, aeval x (c a b l) * D (x l)) := fun D =>
    hc L b x (fun l => D (x l)) _ _ (T.etale_solution_map_iff _ hP) (T.etale_solution_map_iff _ hP)
  have hQ' : T.EtaleSolution (T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (derivation_to_dual_numbers_1 D') P)) b
      fun l => inl (derivation_to_dual_numbers_1 D' (x l)) := T.etale_solution_map_iff _ (T.etale_solution_map_iff _ hP)
  have hP1 : T.EtaleSolution (T.map (dual_number_lift D) (T.map (derivation_to_dual_numbers_1 D') P)) b
      fun l => inl (derivation_to_dual_numbers_1 D' (x l)) + inr (inl (D (x l)) + inr (D (D' (x l)))) :=
    etale_solution_congr_1 T (T.etale_solution_map_iff _ (T.etale_solution_map_iff _ hP)) (by funext l; ext <;> simp [dual_number_lift, derivation_lift_apply, derivation_to_dual_numbers_apply])
  have hP2 : T.EtaleSolution (T.map (polynomial_bound_of_degree_le D') (T.map (derivation_to_dual_numbers_1 D) P)) b
      fun l => inl (derivation_to_dual_numbers_1 D' (x l)) + inr (derivation_to_dual_numbers_1 D' (D (x l))) :=
    etale_solution_congr_1 T (T.etale_solution_map_iff _ (T.etale_solution_map_iff _ hP)) (by funext l; ext <;> simp [polynomial_bound_of_degree_le, derivation_lift_apply, derivation_to_dual_numbers_apply])
  have h12 := etale_solution_dual_number T h0 ht (hc _ b _ _ _ _ hP1 hQ') (hc _ b _ _ _ _ hP2 hQ')
  rw [sub_sub_sub_cancel_right] at h12
  have hX1 : T.EtaleSolution (T.map (swap L) (T.map (dual_number_lift D) (T.map (derivation_to_dual_numbers_1 D') P - T.map (inlAlgHom k L L) P))) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) +
        inr (inl (∑ l, aeval x (c a b l) * D' (x l)) + inr (D (∑ l, aeval x (c a b l) * D' (x l)))) :=
    etale_solution_congr_1 T (T.etale_solution_map_iff _ (T.etale_solution_map_iff _ (homogeneous_component_mem_move D')))
      (by funext a; ext <;> simp [dual_number_swap_apply, dual_number_lift, derivation_lift_apply, algebraMap_eq_inl'])
  have hX2 : T.EtaleSolution (T.map (swap L) (T.map (inlAlgHom k (DualNumber L) (DualNumber L))
      (T.map (derivation_to_dual_numbers_1 D') P - T.map (inlAlgHom k L L) P))) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) + inr (inl (∑ l, aeval x (c a b l) * D' (x l))) :=
    etale_solution_congr_1 T (T.etale_solution_map_iff _ (T.etale_solution_map_iff _ (homogeneous_component_mem_move D'))) (by funext a; ext <;> simp [dual_number_swap_apply, algebraMap_eq_inl'])
  have h_loc_16845 := etale_solution_congr_1 T (T.etale_solution_map_iff (swap L) (etale_solution_dual_number T h0 ht hX1 hX2))
    (show _ = fun a => inl (algebraMap k (DualNumber L) (e a)) +
      inr (inr (D (∑ l, aeval x (c a b l) * D' (x l)))) by
        funext a; ext <;> simp [dual_number_swap_apply, algebraMap_eq_inl'])
  rw [map_sub, map_map_witt_lift T (swap L) (swap L) (AlgHom.id k _) (fun s => by ext <;> simp [dual_number_swap_apply]),
    map_map_witt_lift T (swap L) (swap L) (AlgHom.id k _) (fun s => by ext <;> simp [dual_number_swap_apply]), T.map_id,
    T.map_id] at h_loc_16845
  have h_le_4943 : T.EtaleSolution (T.map (polynomial_bound_of_degree_le D') (T.map (derivation_to_dual_numbers_1 D) P - T.map (inlAlgHom k L L) P)) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) +
        inr (inl (∑ l, aeval x (c a b l) * D (x l)) + inr (D' (∑ l, aeval x (c a b l) * D (x l)))) :=
    etale_solution_congr_1 T (T.etale_solution_map_iff _ (homogeneous_component_mem_move D))
      (by funext a; ext <;> simp [polynomial_bound_of_degree_le, derivation_lift_apply, derivation_to_dual_numbers_apply, algebraMap_eq_inl'])
  have h_loc_7209 : T.EtaleSolution (T.map (paired_bounds_of_iterate_le L) (T.map (derivation_to_dual_numbers_1 D) P - T.map (inlAlgHom k L L) P)) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) + inr (inl (∑ l, aeval x (c a b l) * D (x l))) :=
    etale_solution_congr_1 T (T.etale_solution_map_iff _ (homogeneous_component_mem_move D)) (by funext a; ext <;> simp [dual_number_bound, algebraMap_eq_inl'])
  have hV := etale_solution_dual_number T h0 ht h_loc_16845 (etale_solution_dual_number T h0 ht h_le_4943 h_loc_7209)
  have e1 : T.map (dual_number_lift D) (T.map (inlAlgHom k L L) P) = T.map (paired_bounds_of_iterate_le L) (T.map (derivation_to_dual_numbers_1 D) P) := by
    rw [T.map_map, T.map_map, dual_derivation_comp_inl]
  have e2 : T.map (polynomial_bound_of_degree_le D') (T.map (inlAlgHom k L L) P) =
      T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (derivation_to_dual_numbers_1 D') P) := by
    rw [T.map_map, T.map_map, lifted_derivation_comp_inl]
  have spe_100 : T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (inlAlgHom k L L) P) =
      T.map (paired_bounds_of_iterate_le L) (T.map (inlAlgHom k L L) P) := by
    rw [T.map_map, T.map_map, dual_number_inclusions_commute]
  have h_mem_1423 : T.map (dual_number_lift D) (T.map (derivation_to_dual_numbers_1 D') P - T.map (inlAlgHom k L L) P) -
      T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (derivation_to_dual_numbers_1 D') P - T.map (inlAlgHom k L L) P) -
      (T.map (polynomial_bound_of_degree_le D') (T.map (derivation_to_dual_numbers_1 D) P - T.map (inlAlgHom k L L) P) -
        T.map (paired_bounds_of_iterate_le L) (T.map (derivation_to_dual_numbers_1 D) P - T.map (inlAlgHom k L L) P)) =
      T.map (dual_number_lift D) (T.map (derivation_to_dual_numbers_1 D') P) - T.map (polynomial_bound_of_degree_le D') (T.map (derivation_to_dual_numbers_1 D) P) := by
    simp only [map_sub, e1, e2, spe_100]; abel
  rw [h_mem_1423] at hV
  have key := congrArg (fun u => u.snd.snd) (congrFun (etale_solution_unique T hV h12) a)
  simp only [mv_aeval_comp_alg_hom] at key
  simp [derivation_to_dual_numbers_apply, TrivSqZeroExt.snd_sum, Derivation.commutator_apply, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at key ⊢
  clear * - key
  linear_combination key

end Corollaries_1.LogCotangent_1
