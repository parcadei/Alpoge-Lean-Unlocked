module
public import P.PairedBoundsOfIterateLe_M82058

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.prime_ring_polynomial_factorization_condition
open MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialGroupFunctor ρ)

def collapse_dual_numbers_1 (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber R :=
  derivation_of_leibniz_2 ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.snd.fst)
    (fun a b => by simp) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem dual_number_map_apply (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    collapse_dual_numbers_1 (k := k) R s = inl s.fst.fst + inr s.snd.fst := rfl

def collapse_dual_numbers (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber R :=
  derivation_of_leibniz_2 ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.fst.snd + s.snd.fst)
    (fun a b => by simp; ring) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem collapse_dual_numbers_apply (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    collapse_dual_numbers (k := k) R s = inl s.fst.fst + inr (s.fst.snd + s.snd.fst) := rfl

theorem eq_zero_of_etale_solution {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.EtaleSolution (0 : T.WittCoordinateLift k) o e) {R : Type} [CommRing R]
    [Algebra k R] {P : T.WittCoordinateLift (DualNumber R)} (h : T.EtaleSolution P o fun a => inl (algebraMap k R (e a))) : P = 0 :=
  etale_solution_eq T h (zero_etale_solution T h0 _) (by funext a; simp [algebraMap_eq_inl'])

theorem lifting_condition_of_etale_solution {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.EtaleSolution (0 : T.WittCoordinateLift k) o e) : T.etale_coordinate_condition_1 o e := by
  intro R _ _ m m' P Q hP hQ
  set Z := T.map (paired_bounds_of_iterate_le R) P + T.map (inlAlgHom k (DualNumber R) (DualNumber R)) Q
  have h_diff : T.map (fstHom k (DualNumber R) (DualNumber R)) Z = Q := by
    rw [map_add, map_map_witt_lift T (inlAlgHom k (DualNumber R) (DualNumber R)) _ (AlgHom.id k _) (fun u => rfl), T.map_id,
      map_map_witt_lift T (paired_bounds_of_iterate_le R) _ ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => by ext <;> simp [dual_number_bound])]
    rw [eq_zero_of_etale_solution T h0 (etale_solution_congr_1 T (T.etale_solution_map_iff _ hP) (by funext a; simp [algebraMap_eq_inl'])), zero_add]
  obtain ⟨z, hz⟩ := exists_etale_solution_lift T (fstHom k (DualNumber R) (DualNumber R)) (fun u => ⟨inl u, rfl⟩)
    (fun s hs => nilpotent_of_fst_eq_zero hs) Z ⟨_, h_diff ▸ hQ⟩
  have h1 := etale_solution_unique T (h_diff ▸ T.etale_solution_map_iff _ hz) hQ
  have map_zeta_ratio : T.map (collapse_dual_numbers_1 R) Z = P := by
    rw [map_add, map_map_witt_lift T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [dual_number_bound, dual_number_map_apply]),
      T.map_id, map_map_witt_lift T _ _ ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => by ext <;> simp [dual_number_map_apply])]
    rw [eq_zero_of_etale_solution T h0 (etale_solution_congr_1 T (T.etale_solution_map_iff _ hQ) (by funext a; simp [algebraMap_eq_inl'])), add_zero]
  have h2 := etale_solution_unique T (map_zeta_ratio ▸ T.etale_solution_map_iff _ hz) hP
  have hZ2 : T.map (collapse_dual_numbers R) Z = P + Q := by
    rw [map_add, map_map_witt_lift T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [dual_number_bound, collapse_dual_numbers_apply]),
      map_map_witt_lift T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [collapse_dual_numbers_apply]), T.map_id, T.map_id]
  refine etale_solution_congr_1 T (hZ2 ▸ T.etale_solution_map_iff _ hz) (funext fun a => ?_)
  have e1 := congrFun h1 a
  have e2 := congrFun h2 a
  have pair_eq_code_of_equality : (z a).fst.fst = algebraMap k R (e a) := by
    simpa [dual_number_map_apply] using congrArg TrivSqZeroExt.fst e2
  have f1 : (z a).fst.snd = m' a := by simpa using congrArg TrivSqZeroExt.snd e1
  have f2 : (z a).snd.fst = m a := by simpa [dual_number_map_apply] using congrArg TrivSqZeroExt.snd e2
  ext
  · simp [collapse_dual_numbers_apply, pair_eq_code_of_equality]
  · simp [collapse_dual_numbers_apply, f1, f2, add_comm]

end Corollaries_1.LogCotangent_1.prime_ring_polynomial_factorization_condition
