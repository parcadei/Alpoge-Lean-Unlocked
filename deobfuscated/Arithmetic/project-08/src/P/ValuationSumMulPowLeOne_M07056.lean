module
public import P.PadicClosureEmbedding_M65051
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate

public section

namespace w_arith.Variants_1.is_surjective_mod_prime

namespace exists_simultaneous_unit_pairings

variable {L : Type*} [Field L] {v : AbsoluteValue L ℝ}

private def finite_place_subring (wed_100 : IsNonarchimedean v) : Subring L where
  carrier := {x | v x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact (mul_le_of_le_one_left (v.nonneg _) ha).trans hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (wed_100 a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

private theorem valuation_sum_mul_pow_le_one (wed_100 : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, v (f i) ≤ 1) : v (∑ i ∈ s, f i) ≤ 1 :=
  Finset.sum_induction f (fun x => v x ≤ 1) (fun a b ha hb => (wed_100 a b).trans (max_le ha hb))
    (by simp) hf

private theorem valuation_sum_lt_one_3 (wed_100 : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, v (f i) < 1) : v (∑ i ∈ s, f i) < 1 :=
  Finset.sum_induction f (fun x => v x < 1) (fun a b ha hb => (wed_100 a b).trans_lt (max_lt ha hb))
    (by simp) hf

private theorem exists_eval_valuation_ge_one (wed_100 : IsNonarchimedean v) {m : ℕ} (t : Fin m → L)
    (ht : ∀ i, v (t i) ≤ 1) (hd : ∀ i j, i ≠ j → v (t i - t j) = 1) (c : Fin m → L)
    (k₀ : Fin m) (hk₀ : v (c k₀) = 1) :
    ∃ i, ¬ v (∑ k : Fin m, t i ^ (k : ℕ) * c k) < 1 := by
  by_contra! h
  set V := Matrix.vandermonde t
  have dif_105 : v V.det = 1 := by
    rw [Matrix.det_vandermonde, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [map_prod]
    exact Finset.prod_eq_one fun j hj => hd j i (Finset.mem_Ioi.mp hj).ne'
  have hadj : ∀ k i, v (V.adjugate k i) ≤ 1 := by
    let N : Matrix (Fin m) (Fin m) (finite_place_subring wed_100) := fun i k =>
      ⟨t i ^ (k : ℕ), Subring.pow_mem _ (ht i) _⟩
    have hN : (finite_place_subring wed_100).subtype.mapMatrix N = V := by
      ext i k
      rfl
    intro k i
    rw [← hN, ← RingHom.map_adjugate]
    exact (N.adjugate k i).2
  have hinv : V.adjugate.mulVec (V.mulVec c) = V.det • c := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key := congrFun hinv k₀
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at key
  have hlt : v (V.det * c k₀) < 1 := by
    rw [← key]
    refine valuation_sum_lt_one_3 wed_100 _ _ fun i _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (hadj k₀ i)).trans_lt (h i)
  rw [map_mul, dif_105, hk₀, one_mul] at hlt
  exact lt_irrefl _ hlt

end exists_simultaneous_unit_pairings

open exists_simultaneous_unit_pairings in
theorem integer_ring_criterion_1 : exists_simultaneous_unit_pairings := by
  intro L _ v X _ U wed_100 hint hunit hS
  classical
  obtain ⟨S, hcard, hS⟩ := hS
  set e := Fintype.equivFin X
  set m := Fintype.card X
  let reduction_of_canonical_height_hypotheses : (X → L) → Finset L := fun u => S.filter fun t => v (∑ x, t ^ (e x : ℕ) * u x) < 1
  have h_loc_9509 : ∀ u ∈ U, (reduction_of_canonical_height_hypotheses u).card < m := by
    intro u hu
    by_contra! hle
    obtain ⟨x₀, hx₀⟩ := hunit u hu
    let t : Fin m → L := fun i => ((reduction_of_canonical_height_hypotheses u).equivFin.symm (Fin.castLE hle i) : L)
    have ht_mem : ∀ i, t i ∈ reduction_of_canonical_height_hypotheses u := fun i => ((reduction_of_canonical_height_hypotheses u).equivFin.symm _).2
    have height_comp_injective_le : Function.Injective t := fun i j hij =>
      Fin.castLE_injective hle ((reduction_of_canonical_height_hypotheses u).equivFin.symm.injective (Subtype.ext hij))
    have htS : ∀ i, t i ∈ S := fun i => (Finset.mem_filter.mp (ht_mem i)).1
    obtain ⟨i, hi⟩ := exists_eval_valuation_ge_one wed_100 t (fun i => (hS _ (htS i)).1)
      (fun i j hij => (hS _ (htS i)).2 _ (htS j) (height_comp_injective_le.ne hij))
      (fun k => u (e.symm k)) (e x₀) (by simpa using hx₀)
    apply hi
    have hsum := e.symm.sum_comp (fun x => t i ^ (e x : ℕ) * u x)
    simp only [Equiv.apply_symm_apply] at hsum
    rw [hsum]
    exact (Finset.mem_filter.mp (ht_mem i)).2
  have hlt : (U.biUnion reduction_of_canonical_height_hypotheses).card < S.card :=
    calc (U.biUnion reduction_of_canonical_height_hypotheses).card ≤ ∑ u ∈ U, (reduction_of_canonical_height_hypotheses u).card := Finset.card_biUnion_le
      _ ≤ U.card • m := Finset.sum_le_card_nsmul _ _ _ fun u hu => (h_loc_9509 u hu).le
      _ < S.card := by rwa [smul_eq_mul]
  obtain ⟨t, htS, h_arg_3437⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have ht : ∀ k : ℕ, v (t ^ k) ≤ 1 := fun k => by
    rw [map_pow]
    exact pow_le_one₀ (v.nonneg _) (hS t htS).1
  refine ⟨fun x => t ^ (e x : ℕ), fun x => ht _, fun u hu => le_antisymm ?_ ?_⟩
  · refine valuation_sum_mul_pow_le_one wed_100 _ _ fun x _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (ht _)).trans (hint u hu x)
  · exact not_lt.mp fun h => h_arg_3437 (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨htS, h⟩⟩)

end w_arith.Variants_1.is_surjective_mod_prime
