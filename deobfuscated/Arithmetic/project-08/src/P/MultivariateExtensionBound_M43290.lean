module

public import P.ExtensionDegreeCondition_M52356

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField Module Polynomial
open Corollaries_1.Curves_1 Corollaries_1.DedekindExtensions_1

variable {K : Type} [Field K]

private lemma eval_of_degree_le_one {R : Type*} [CommSemiring R] {p : R[X]}
    (h : p.natDegree ≤ 1) (x : R) :
    p.eval x = p.coeff 1 * x + p.coeff 0 := by
  rw [eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma eval_bidegree_one {Q : K[X][X]} (hQ : DegreeLe_1 Q 1) (x y : K) :
    Q.evalEval x y = (Q.coeff 1).coeff 1 * x * y + (Q.coeff 0).coeff 1 * x +
      (Q.coeff 1).coeff 0 * y + (Q.coeff 0).coeff 0 := by
  rw [evalEval, eval_of_degree_le_one hQ.1, eval_add, eval_mul, eval_C,
    eval_of_degree_le_one (hQ.2 1), eval_of_degree_le_one (hQ.2 0)]
  ring

private lemma coeff_tuple_ne_zero {Q : K[X][X]} (hQ : DegreeLe_1 Q 1) (h0 : Q ≠ 0) :
    ((Q.coeff 1).coeff 1, (Q.coeff 0).coeff 1, (Q.coeff 1).coeff 0, (Q.coeff 0).coeff 0) ≠
      (0, 0, 0, 0) := by
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h_loc_5274, hei_103, hlo_156, h_loc_19828⟩ := h
  refine h0 (Polynomial.ext fun i ↦ Polynomial.ext fun j ↦ ?_)
  rw [coeff_zero, coeff_zero]
  rcases lt_or_ge 1 i with hi | hi
  · rw [coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt hi), coeff_zero]
  rcases lt_or_ge 1 j with hj | hj
  · exact coeff_eq_zero_of_natDegree_lt ((hQ.2 i).trans_lt hj)
  interval_cases i <;> interval_cases j <;> assumption

variable [NumberField K]

private lemma graph_filter_encard (σ : K ≃ₐ[ℚ] K) (S : Set K) (R : K × K → Prop) :
    {p ∈ (fun z ↦ (z, σ z)) '' S | R p}.encard = {z ∈ S | R (z, σ z)}.encard := by
  have hinj : Function.Injective fun z : K ↦ (z, σ z) := fun _ _ h ↦ congrArg Prod.fst h
  rw [← hinj.encard_image]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hR⟩
    exact ⟨z, ⟨hz, hR⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hR⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hR⟩

private lemma graph_difference_product_is_square {σ : K ≃ₐ[ℚ] K} {S : Set K} (hS : automorphism_set_condition_2 σ S)
    {p q : K × K} (hp : p ∈ (fun z ↦ (z, σ z)) '' S) (hq : q ∈ (fun z ↦ (z, σ z)) '' S) :
    IsSquare ((p.1 - q.1) * (p.2 - q.2)) := by
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨w, hw, rfl⟩ := hq
  obtain ⟨r, hr⟩ := hS z hz w hw
  exact ⟨r, by rw [← map_sub, hr, sq]⟩

private lemma irreducible_grid_point_bound (hswap : finite_norm_condition) {B n N' : ℕ}
    (h_loc_20058 : iterate_growth_condition_1 n 2 N') {σ : K ≃ₐ[ℚ] K} {S : Set K} (hK : finrank ℚ K = 2)
    (hS : automorphism_set_condition_2 σ S) (hB : bounded_galois_orbit σ S B) {Q : K[X][X]} (hQ : Irreducible Q)
    (exists_weighted_homogeneous_monic_relation : DegreeLe_1 Q n) :
    {p ∈ (fun z ↦ (z, σ z)) '' S | Q.evalEval p.1 p.2 = 0}.encard ≤ (B + N' : ℕ) := by
  set T := {p ∈ (fun z ↦ (z, σ z)) '' S | Q.evalEval p.1 p.2 = 0}
  obtain ⟨hiff, hss, hirr, heval⟩ := hswap K Q
  have hN' : ((N' : ℕ) : ℕ∞) ≤ (B + N' : ℕ) := by exact_mod_cast Nat.le_add_left N' B
  by_cases h2 : 2 ≤ Q.natDegree
  · exact (h_loc_20058 K Q T hK hQ h2 exists_weighted_homogeneous_monic_relation (fun p hp ↦ hp.2)
      fun p hp q hq ↦ graph_difference_product_is_square hS hp.1 hq.1).trans hN'
  by_cases h2' : 2 ≤ (Bivariate.swap Q).natDegree
  · have h_le_2070 : DegreeLe_1 (Bivariate.swap Q) n := ((hswap K _).1 n).2
      ⟨((hiff n).1 exists_weighted_homogeneous_monic_relation).2, by rw [hss]; exact ((hiff n).1 exists_weighted_homogeneous_monic_relation).1⟩
    have hT := h_loc_20058 K _ (Prod.swap '' T) hK (hirr hQ) h2' h_le_2070
      (by rintro _ ⟨p, hp, rfl⟩; rw [Prod.fst_swap, Prod.snd_swap, heval]; exact hp.2)
      (by
        rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
        rw [Prod.fst_swap, Prod.snd_swap, Prod.fst_swap, Prod.snd_swap, mul_comm]
        exact graph_difference_product_is_square hS hp.1 hq.1)
    rw [Prod.swap_injective.encard_image] at hT
    exact hT.trans hN'
  have h_loc_3705 : DegreeLe_1 Q 1 := ((hiff 1).2 ⟨by omega, by omega⟩)
  refine (le_of_eq (graph_filter_encard σ S _)).trans ?_
  refine le_trans ?_ ((hB _ _ _ _ (coeff_tuple_ne_zero h_loc_3705 hQ.ne_zero)).trans
    (by exact_mod_cast Nat.le_add_right B N'))
  refine Set.encard_le_encard fun z hz ↦ ⟨hz.1, ?_⟩
  rw [← hz.2, eval_bidegree_one h_loc_3705]

theorem multivariate_extension_bound : intermediate_field_generator_condition_1 := by
  intro h_loc_4251 hswap h_loc_3054 h_loc_7890 B n N N' h_loc_11649 h_loc_20058 K _ _ σ S hK hS hB
  have hle : ((N : ℕ) : ℕ∞) + (2 * n * (B + N') : ℕ) + 1 = (N + 2 * n * (B + N') + 1 : ℕ) := by
    push_cast; rfl
  rcases le_or_gt S.encard N with hN | hN
  · exact hN.trans (by exact_mod_cast (by omega : N ≤ N + 2 * n * (B + N') + 1))
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, P, hP0, hPdeg, hoff⟩ := h_loc_11649 K σ S hK hS hB hN
  obtain ⟨hinj, -, h_arg_904, h_arg_8525⟩ := h_loc_4251 K σ S a b c hab hac hbc
  set S' := product_expansion_of_local_factors a b c '' (S \ {c})
  have hS' : automorphism_set_condition_2 σ S' := h_arg_904 ha hb hc hS
  obtain ⟨G, hne_106, h_le_8386, h_loc_7162⟩ := h_loc_3054 K P n hP0 hPdeg
  have hon : {z ∈ S' | MvPolynomial.aeval ![z, σ z] P = 0}.encard ≤ (2 * n * (B + N') : ℕ) := by
    have h := h_loc_7890 K ((fun z ↦ (z, σ z)) '' S') n (B + N')
      (fun Q hQ exists_weighted_homogeneous_monic_relation ↦ irreducible_grid_point_bound hswap h_loc_20058 hK hS' (h_arg_8525 B hB) hQ exists_weighted_homogeneous_monic_relation) G hne_106 h_le_8386
    rw [graph_filter_encard] at h
    simpa only [h_loc_7162] using h
  have hsplit : S' ⊆ {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0} ∪
      {z ∈ S' | MvPolynomial.aeval ![z, σ z] P = 0} := fun z hz ↦
    (em (MvPolynomial.aeval ![z, σ z] P = 0)).elim (fun h ↦ Or.inr ⟨hz, h⟩)
      fun h ↦ Or.inl ⟨hz, h⟩
  calc S.encard = (S \ {c}).encard + 1 := (Set.encard_sdiff_singleton_add_one hc).symm
    _ = S'.encard + 1 := by rw [(hinj.mono fun _ hz ↦ hz.2).encard_image]
    _ ≤ N + (2 * n * (B + N') : ℕ) + 1 := by
      gcongr
      exact (Set.encard_le_encard hsplit).trans
        ((Set.encard_union_le _ _).trans (add_le_add hoff hon))
    _ = (N + 2 * n * (B + N') + 1 : ℕ) := hle

end Corollaries_1.ArithmeticHeights_1
