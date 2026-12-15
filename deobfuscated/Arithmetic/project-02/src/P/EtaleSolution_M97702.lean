module
public import P.CutOutInWeight_M81117

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AdditiveGroupFunctorLift
variable {T : PolynomialGroupFunctor ρ} {t : ℕ} {E : AdditiveGroupFunctorLift T t}

def admissible_order (r t : ℕ) (c : Fin (polynomial_order_bound_1 r t + 1)) : Prop :=
  (index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none

theorem diagonal_index_iff (c : Fin (polynomial_order_bound_1 r t + 1)) :
    admissible_order r t c ↔ ∃ b, c = (index r t).symm (b, b, none) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(index r t c).1, (index r t).injective ?_⟩
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (Prod.ext h1 h2)
  · rintro ⟨b, rfl⟩
    simp [admissible_order]

namespace AffineChartSections
variable (D : E.AffineChartSections) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k}

def EtaleSolution {R : Type} [CommRing R] [Algebra k R] (P : E.WittCoordinateLift R) (c : Fin (polynomial_order_bound_1 r t + 1))
    (y : Fin (polynomial_order_bound_1 r t + 1) → R) : Prop :=
  (admissible_order r t c ∨ Subsingleton R) ∧ ∃ (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (h : T.EtaleSolution (E.proj P) (index r t c).1 x),
    P = D.sec (index r t c).1 R ⟨x, T.etale_solution_reindex_iff h⟩ + E.witt_transform_of_linear_independent (.ofMul u) ∧ y = D.exists_embedding_tensor_retraction (index r t c).1 x u

private theorem section_mul_unit {R : Type} [CommRing R] [Algebra k R] {P : E.WittCoordinateLift R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.EtaleSolution (E.proj P) b x) :
    ∃ u : Fin t → Rˣ, P = D.sec b R ⟨x, T.etale_solution_reindex_iff h⟩ + E.witt_transform_of_linear_independent (.ofMul u) := by
  have h0 : E.proj (P - D.sec b R ⟨x, T.etale_solution_reindex_iff h⟩) = 0 := by
    rw [map_sub, T.ext (D.proj_sec_etale_solution b R ⟨x, T.etale_solution_reindex_iff h⟩) h, sub_self]
  obtain ⟨u, hu⟩ := (E.exact _).1 h0
  exact ⟨Additive.toMul u, by rw [ofMul_toMul, hu]; abel⟩

private theorem etale_solution_coordinate {R : Type} [CommRing R] [Algebra k R] {P : E.WittCoordinateLift R} {c : Fin (polynomial_order_bound_1 r t + 1)}
    {b : Fin (r + 1)} {x : Fin (r + 1) → R} {u : Fin t → Rˣ} (hc : admissible_order r t c ∨ Subsingleton R)
    (hb : (index r t c).1 = b) (h : T.EtaleSolution (E.proj P) b x) (hP : P = D.sec b R ⟨x, T.etale_solution_reindex_iff h⟩ + E.witt_transform_of_linear_independent (.ofMul u)) :
    D.EtaleSolution P c (D.exists_embedding_tensor_retraction b x u) := by
  subst hb
  exact ⟨hc, x, u, h, hP, rfl⟩

private theorem tensor_retraction_base_apply {R : Type} [CommRing R] [Algebra k R] {Q : T.WittCoordinateLift R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.EtaleSolution Q b x) (u : Fin t → Rˣ) (l : Fin (r + 1)) :
    D.exists_embedding_tensor_retraction b x u ((index r t).symm (b, l, none)) = x l := by
  simp only [exists_embedding_tensor_retraction, Equiv.apply_symm_apply, unit_or_inverse_none, mul_one, D.etale_solution_spec b R Q x h]

private theorem section_unit_coordinate {R : Type} [CommRing R] [Algebra k R] {Q : T.WittCoordinateLift R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.EtaleSolution Q b x) (u : Fin t → Rˣ) (j : Fin t) :
    D.exists_embedding_tensor_retraction b x u ((index r t).symm (b, b, some (j, true))) = u j := by
  simp only [exists_embedding_tensor_retraction, Equiv.apply_symm_apply, D.etale_solution_spec b R Q x h, (T.etale_solution_reindex_iff h).1, unit_or_inverse, one_mul]

private theorem section_translate_eq {R : Type} [CommRing R] [Algebra k R] {Q : T.WittCoordinateLift R} {b b' : Fin (r + 1)}
    {x x' : Fin (r + 1) → R} (hx : T.EtaleSolution Q b x) (hx' : T.EtaleSolution Q b' x') {u u' : Fin t → Rˣ}
    (h : D.sec b R ⟨x, T.etale_solution_reindex_iff hx⟩ + E.witt_transform_of_linear_independent (.ofMul u) = D.sec b' R ⟨x', T.etale_solution_reindex_iff hx'⟩ + E.witt_transform_of_linear_independent (.ofMul u')) :
    D.exists_embedding_tensor_retraction b x u = x b' ^ (D.N + 1) • D.exists_embedding_tensor_retraction b' x' u' := by
  have hd : D.sec b R ⟨x, T.etale_solution_reindex_iff hx⟩ - D.sec b' R ⟨x', T.etale_solution_reindex_iff hx'⟩ = E.witt_transform_of_linear_independent (.ofMul (u' / u)) := by
    rw [ofMul_div, map_sub, sub_eq_sub_iff_add_eq_add, h, add_comm]
  have hxx := T.integral_scheme_condition_1 hx hx'
  funext c
  have hp : unit_or_inverse u' (index r t c).2.2 = unit_or_inverse (u' / u) (index r t c).2.2 * unit_or_inverse u (index r t c).2.2 := by
    rw [← unit_or_inverse_mul, div_mul_cancel]
  simp only [exists_embedding_tensor_retraction, Pi.smul_apply, smul_eq_mul]
  rw [D.aeval_chart_transition b b' R Q x x' hx hx' _ hd, hp, congrFun hxx (index r t c).2.1, Pi.smul_apply, smul_eq_mul]
  ring

section
variable (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) (hV : D.witt_growth_condition ρ') (hC : D.CutOutInWeight_1 ρ')
include hT hV hC

theorem etale_solution_spec_1 {R : Type} [CommRing R] [Algebra k R] {P : E.WittCoordinateLift R} {j x} (h : D.EtaleSolution P j x) :
    x j = 1 ∧ ∀ i, aeval x (ρ' i) = 0 := by
  obtain ⟨hc, x0, u, h0, -, rfl⟩ := h
  refine ⟨?_, hV R _ x0 u (T.etale_solution_reindex_iff h0).1 (T.etale_solution_reindex_iff h0).2⟩
  rcases hc with hc | hc
  · have hj : j = (index r t).symm ((index r t j).1, (index r t j).1, none) :=
      (index r t).injective (by rw [Equiv.apply_symm_apply]; exact Prod.ext rfl (Prod.ext hc.1 hc.2))
    have h2 := D.tensor_retraction_base_apply h0 u (index r t j).1
    rw [← hj] at h2
    rw [h2, (T.etale_solution_reindex_iff h0).1]
  · exact Subsingleton.elim _ _

theorem index_condition_of_etale_solution {R : Type} [CommRing R] [Algebra k R] [Nontrivial R] {P : E.WittCoordinateLift R} {j x} (h : D.EtaleSolution P j x) :
    admissible_order r t j :=
  h.1.resolve_right (not_subsingleton R)

theorem exists_lift_etale_solution {R : Type} [CommRing R] [Algebra k R] {j} {x : Fin (polynomial_order_bound_1 r t + 1) → R}
    (hj : admissible_order r t j) (h1 : x j = 1) (h0 : ∀ i, aeval x (ρ' i) = 0) : ∃ P : E.WittCoordinateLift R, D.EtaleSolution P j x := by
  obtain ⟨b, rfl⟩ := (diagonal_index_iff j).1 hj
  obtain ⟨x0, u, hb, hρ, rfl⟩ := hC R b x h1 h0
  have h_loc_2874 : T.EtaleSolution (E.proj (D.sec b R ⟨x0, hb, hρ⟩ + E.witt_transform_of_linear_independent (.ofMul u))) b x0 := by
    rw [map_add, (E.exact (E.witt_transform_of_linear_independent (.ofMul u))).2 ⟨_, rfl⟩, add_zero]
    exact D.proj_sec_etale_solution b R _
  exact ⟨_, D.etale_solution_coordinate (Or.inl hj) (congrArg Prod.fst (Equiv.apply_symm_apply _ _)) h_loc_2874 rfl⟩

theorem etale_solution_eq {R : Type} [CommRing R] [Algebra k R] {P Q : E.WittCoordinateLift R} {j x} (hP : D.EtaleSolution P j x) (hQ : D.EtaleSolution Q j x) :
    P = Q := by
  obtain ⟨-, x0, u, h0, hP, rfl⟩ := hP
  obtain ⟨-, x1, u1, h1, hQ, hxy⟩ := hQ
  have hx : x0 = x1 := funext fun l => by
    have := congrFun hxy ((index r t).symm ((index r t j).1, l, none))
    rwa [D.tensor_retraction_base_apply h0 u, D.tensor_retraction_base_apply h1 u1] at this
  subst hx
  have hu : u = u1 := funext fun m => Units.ext (by
    have := congrFun hxy ((index r t).symm ((index r t j).1, (index r t j).1, some (m, true)))
    rwa [D.section_unit_coordinate h0 u, D.section_unit_coordinate h1 u1] at this)
  subst hu
  exact hP.trans hQ.symm

theorem etale_solution_eq_smul {R : Type} [CommRing R] [Algebra k R] {P : E.WittCoordinateLift R} {i j x y} (hx : D.EtaleSolution P j x)
    (hy : D.EtaleSolution P i y) : x = x i • y := by
  have hy1 := (D.etale_solution_spec_1 hT hV hC hy).1
  obtain ⟨-, x0, u, h0, hP0, rfl⟩ := hx
  obtain ⟨-, x1, u1, h1, hP1, rfl⟩ := hy
  rw [D.section_translate_eq h0 h1 (hP0.symm.trans hP1), Pi.smul_apply, hy1, smul_eq_mul, mul_one]

theorem etale_solution_rescale {R : Type} [CommRing R] [Algebra k R] {P : E.WittCoordinateLift R} {i j x} {u : R} (hi : admissible_order r t i)
    (hx : D.EtaleSolution P j x) (hu : u * x i = 1) : D.EtaleSolution P i (u • x) := by
  obtain ⟨-, x0, w, h0, hP0, rfl⟩ := hx
  obtain ⟨b', rfl⟩ := (diagonal_index_iff i).1 hi
  have hib : index r t ((index r t).symm (b', b', none)) = (b', b', none) := Equiv.apply_symm_apply _ _
  have hxi : D.exists_embedding_tensor_retraction (index r t j).1 x0 w ((index r t).symm (b', b', none)) = x0 b' ^ (D.N + 1) := by
    simp only [exists_embedding_tensor_retraction, hib, D.coefficient_none_eq_pow, unit_or_inverse_none, mul_one, map_pow, aeval_X]
    ring
  rw [hxi] at hu
  have h1 := T.smul (hT b') h0 (show u * x0 b' ^ D.N * x0 b' = 1 by rw [← hu]; ring)
  obtain ⟨tez_100, hP1⟩ := D.section_mul_unit h1
  rw [D.section_translate_eq h0 h1 (hP0.symm.trans hP1), smul_smul, hu, one_smul]
  exact D.etale_solution_coordinate (Or.inl hi) (congrArg Prod.fst hib) h1 hP1

theorem map_etale_solution {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) {P : E.WittCoordinateLift R}
    {j x} (h : D.EtaleSolution P j x) : D.EtaleSolution (E.map f P) j fun l => f (x l) := by
  obtain ⟨hc, x0, u, h0, hP, rfl⟩ := h
  have h1 : T.EtaleSolution (E.proj (E.map f P)) (index r t j).1 fun l => f (x0 l) := by
    rw [E.proj_map]
    exact T.etale_solution_map_iff f h0
  have hP1 : E.map f P = D.sec (index r t j).1 S ⟨_, T.etale_solution_reindex_iff h1⟩ +
      E.witt_transform_of_linear_independent (.ofMul fun m => Units.map (f : R →* S) (u m)) := by
    conv_lhs => rw [hP, map_add, E.map_units_compatibility, D.map_section _ R S f _ ⟨_, T.etale_solution_reindex_iff h1⟩ fun l => rfl]
  have hc' : admissible_order r t j ∨ Subsingleton S := hc.imp id fun hR =>
    subsingleton_of_zero_eq_one (by simpa using congrArg f (@Subsingleton.elim R hR 0 1))
  have hu : ∀ ε, unit_or_inverse (fun m => Units.map (f : R →* S) (u m)) ε = f (unit_or_inverse u ε) :=
    unit_or_inverse_map (f : R →+* S) u
  convert D.etale_solution_coordinate hc' rfl h1 hP1 using 1
  funext c
  simp only [exists_embedding_tensor_retraction, map_mul, hu]
  rw [comp_aeval_apply]

theorem exists_etale_solution_2 {L : Type} [Field L] [Algebra k L] (P : E.WittCoordinateLift L) : ∃ j x, D.EtaleSolution P j x := by
  obtain ⟨b, x0, h0⟩ := T.cover (E.proj P)
  obtain ⟨u, hP⟩ := D.section_mul_unit h0
  exact ⟨_, _, D.etale_solution_coordinate (Or.inl ((diagonal_index_iff _).2 ⟨b, rfl⟩))
    (congrArg Prod.fst (Equiv.apply_symm_apply _ _)) h0 hP⟩

theorem exists_etale_solution_iff_map_eq_top_1 {R : Type} [CommRing R] [Algebra k R] (P : E.WittCoordinateLift R) (j) : ∃ I : Ideal R,
    ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), (∃ y, D.EtaleSolution (E.map f P) j y) ↔ I.map f = ⊤ := by
  by_cases hj : admissible_order r t j
  · obtain ⟨I, hI⟩ := T.isOpen (E.proj P) (index r t j).1
    refine ⟨I, fun S _ _ f => ?_⟩
    rw [← hI S f]
    constructor
    · rintro ⟨y, -, x0, u, h0, -, -⟩
      rw [E.proj_map] at h0
      exact ⟨x0, h0⟩
    · rintro ⟨x0, h0⟩
      rw [← E.proj_map] at h0
      obtain ⟨u, hP⟩ := D.section_mul_unit h0
      exact ⟨_, D.etale_solution_coordinate (Or.inl hj) rfl h0 hP⟩
  · refine ⟨⊥, fun S _ _ f => ?_⟩
    rw [Ideal.map_bot]
    constructor
    · rintro ⟨y, hc, -⟩
      haveI := hc.resolve_left hj
      exact (Ideal.eq_top_iff_one _).2 (by rw [Subsingleton.elim (1 : S) 0]; exact zero_mem _)
    · intro htop
      haveI : Subsingleton S := subsingleton_of_zero_eq_one (Ideal.mem_bot.1 ((Ideal.eq_top_iff_one _).1 htop)).symm
      obtain ⟨I, hI⟩ := T.isOpen (E.proj (E.map f P)) (index r t j).1
      obtain ⟨x0, h0⟩ := (hI S (AlgHom.id k S)).2
        ((Ideal.eq_top_iff_one _).2 (by rw [Subsingleton.elim (1 : S) 0]; exact zero_mem _))
      rw [T.map_id] at h0
      obtain ⟨u, hP⟩ := D.section_mul_unit h0
      exact ⟨_, D.etale_solution_coordinate (Or.inr inferInstance) rfl h0 hP⟩

end

def group (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) (hV : D.witt_growth_condition ρ') (hC : D.CutOutInWeight_1 ρ') : PolynomialGroupFunctor ρ' where
  WittCoordinateLift := E.WittCoordinateLift
  map := E.map
  map_id := E.map_id
  map_map := E.map_map
  AnalyticGroupCoordinatesAtOne := admissible_order r t
  EtaleSolution := D.EtaleSolution
  etale_solution_reindex_iff := D.etale_solution_spec_1 hT hV hC
  smooth_coordinates_of_affine_open := D.index_condition_of_etale_solution hT hV hC
  exists_etale_solution := D.exists_lift_etale_solution hT hV hC
  ext := D.etale_solution_eq hT hV hC
  integral_scheme_condition_1 := D.etale_solution_eq_smul hT hV hC
  smul := D.etale_solution_rescale hT hV hC
  etale_solution_map_iff := D.map_etale_solution hT hV hC
  cover := D.exists_etale_solution_2 hT hV hC
  isOpen := D.exists_etale_solution_iff_map_eq_top_1 hT hV hC

end AffineChartSections
end AdditiveGroupFunctorLift
end Corollaries_1.LogCotangent_1
