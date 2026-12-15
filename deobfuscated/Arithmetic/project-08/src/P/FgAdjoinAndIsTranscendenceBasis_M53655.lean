module
public import P.IntermediateFieldPolynomialCondition_M53106

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial IntermediateField Module
open Corollaries_1.Curves_1 (Med_100 plane_parametrization_condition)

namespace intermediate_field_polynomial_condition_54

def bivariate_degree_bound_1 {R : Type*} [CommRing R] (p : R[X][X]) (b : ℕ) : Prop := ∀ i, (p.coeff i).natDegree ≤ b

variable {R : Type*} [CommRing R]

theorem bivariate_degree_bound_1.mono {p : R[X][X]} {a b : ℕ} (h : bivariate_degree_bound_1 p a) (hab : a ≤ b) : bivariate_degree_bound_1 p b :=
  fun i => (h i).trans hab

theorem bivariate_degree_bound_const (c : R[X]) : bivariate_degree_bound_1 (C c) c.natDegree := by
  intro i
  rw [coeff_C]
  split_ifs <;> simp

theorem bivariate_degree_outer_variable : bivariate_degree_bound_1 (X : R[X][X]) 0 := by
  intro i
  rw [coeff_X]
  split_ifs <;> simp

theorem bivariate_degree_bound_zero (b : ℕ) : bivariate_degree_bound_1 (0 : R[X][X]) b := fun i => by simp

theorem bivariate_degree_int_cast (z : ℤ) : bivariate_degree_bound_1 (z : R[X][X]) 0 := by
  intro i
  rw [← C_eq_intCast, coeff_C]
  split_ifs <;> simp

theorem bivariate_degree_bound_1.add {p q : R[X][X]} {b : ℕ} (hp : bivariate_degree_bound_1 p b) (hq : bivariate_degree_bound_1 q b) :
    bivariate_degree_bound_1 (p + q) b := fun i => by
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hp i) (hq i)

theorem bivariate_degree_bound_1.fg_adjoin_and_is_transcendence_basis {p q : R[X][X]} {b : ℕ} (hp : bivariate_degree_bound_1 p b) (hq : bivariate_degree_bound_1 q b) :
    bivariate_degree_bound_1 (p - q) b := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hp i) (hq i))

theorem bivariate_degree_bound_sum {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) {b : ℕ} (h : ∀ i ∈ s, bivariate_degree_bound_1 (f i) b) :
    bivariate_degree_bound_1 (∑ i ∈ s, f i) b := fun e => by
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi e

theorem bivariate_degree_bound_1.mul {p q : R[X][X]} {a b : ℕ} (hp : bivariate_degree_bound_1 p a) (hq : bivariate_degree_bound_1 q b) :
    bivariate_degree_bound_1 (p * q) (a + b) := fun e => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hp _) (hq _))

theorem bivariate_degree_bound_prod {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (b : ι → ℕ)
    (h : ∀ i ∈ s, bivariate_degree_bound_1 (f i) (b i)) : bivariate_degree_bound_1 (∏ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (bivariate_degree_bound_const (1 : R[X])).mono (by simp)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem bivariate_degree_bound_1.pow {p : R[X][X]} {a : ℕ} (hp : bivariate_degree_bound_1 p a) (e : ℕ) : bivariate_degree_bound_1 (p ^ e) (e * a) := by
  simpa using bivariate_degree_bound_prod (Finset.range e) (fun _ => p) (fun _ => a) fun _ _ => hp

theorem bivariate_degree_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R[X][X]) {b : ℕ}
    (h : ∀ i j, bivariate_degree_bound_1 (A i j) b) : bivariate_degree_bound_1 A.det (Fintype.card n * b) := by
  rw [Matrix.det_apply']
  refine bivariate_degree_bound_sum _ _ fun σ _ => ?_
  have height_bound_prod := bivariate_degree_bound_prod Finset.univ (fun i => A (σ i) i) (fun _ => b) fun i _ => h _ _
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at height_bound_prod
  simpa using (bivariate_degree_int_cast _).mul height_bound_prod

theorem nat_degree_det_le_card_mul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R[X]) {b : ℕ}
    (h : ∀ i j, (A i j).natDegree ≤ b) : A.det.natDegree ≤ Fintype.card n * b := by
  have hd := bivariate_degree_det (A.map C) fun i j => (bivariate_degree_bound_const (A i j)).mono (h i j)
  have he : (A.map C).det = C A.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  simpa [he] using hd 0

theorem bivariate_degree_charpoly {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R[X]) {b : ℕ}
    (h : ∀ i j, (M i j).natDegree ≤ b) : bivariate_degree_bound_1 M.charpoly (Fintype.card n * b) := by
  refine bivariate_degree_det _ fun i j => ?_
  rw [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  refine bivariate_degree_bound_1.fg_adjoin_and_is_transcendence_basis ?_ ((bivariate_degree_bound_const _).mono (h i j))
  split_ifs
  · exact bivariate_degree_outer_variable.mono (Nat.zero_le _)
  · exact bivariate_degree_bound_zero _

theorem bivariate_degree_comp_scale (p : R[X][X]) (c : R[X]) {b m : ℕ} (hp : bivariate_degree_bound_1 p b) (hm : p.natDegree ≤ m) :
    bivariate_degree_bound_1 (p.comp (C c * X)) (b + m * c.natDegree) := by
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine bivariate_degree_bound_sum _ _ fun e he => ?_
  have hq : bivariate_degree_bound_1 (C c * X) c.natDegree := by simpa using (bivariate_degree_bound_const c).mul bivariate_degree_outer_variable
  refine ((bivariate_degree_bound_const (p.coeff e)).mul (hq.pow e)).mono (add_le_add ?_ ?_)
  · exact (hp e)
  · exact Nat.mul_le_mul_right _ ((le_natDegree_of_mem_supp e he).trans hm)


section Reduced

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : Med_100 k K)

theorem map_aeval_simple_generator (p : k[X]) :
    algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) p) = aeval 𝓑.t p := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

def polynomial_basis_matrix : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] :=
  fun l l' => ((𝓑.m + 1 : ℕ) : k[X]) * 𝓑.table l l' 0

theorem trace_basis_mul_basis (l l' : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l') = aeval (AdjoinSimple.gen k 𝓑.t) (polynomial_basis_matrix 𝓑 l l') := by
  rw [𝓑.mul_eq, map_sum, Finset.sum_eq_single 0]
  · rw [𝓑.pow_zero_eq, mul_one, ← map_aeval_simple_generator, Algebra.trace_algebraMap, finrank_eq_card_basis 𝓑.ω,
      Fintype.card_fin, polynomial_basis_matrix, map_mul, map_natCast, nsmul_eq_mul, mul_comm]
  · intro a _ ha
    rw [← map_aeval_simple_generator, ← Algebra.smul_def, LinearMap.map_smul, 𝓑.trace_power_specialization a ha, smul_zero]
  · simp

def adjoin_basis_matrix : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ := fun l l' => 𝓑.ω.repr (𝓑.dual l') l

theorem evaluated_matrix_mul_eq_one : (polynomial_basis_matrix 𝓑).map (aeval (AdjoinSimple.gen k 𝓑.t)) * adjoin_basis_matrix 𝓑 = 1 := by
  refine Matrix.ext fun a l' => ?_
  have hsum : 𝓑.ω a * 𝓑.dual l' = ∑ l, adjoin_basis_matrix 𝓑 l l' • (𝓑.ω a * 𝓑.ω l) := by
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_smul_comm _ _ _
  rw [Matrix.mul_apply, Matrix.one_apply, ← 𝓑.trace_dual_basis_mul a l', hsum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul, trace_basis_mul_basis, Matrix.map_apply, mul_comm]

def adjoin_polynomial : k[X] := (polynomial_basis_matrix 𝓑).det

theorem trace_matrix_scaling :
    (polynomial_basis_matrix 𝓑).adjugate.map (aeval (AdjoinSimple.gen k 𝓑.t)) =
      aeval (AdjoinSimple.gen k 𝓑.t) (adjoin_polynomial 𝓑) • adjoin_basis_matrix 𝓑 := by
  set ψ := (aeval (AdjoinSimple.gen k 𝓑.t) : k[X] →ₐ[k] k⟮𝓑.t⟯).toRingHom
  have hadj : (polynomial_basis_matrix 𝓑).adjugate.map ψ = ((polynomial_basis_matrix 𝓑).map ψ).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
  have dif_105 : ψ (adjoin_polynomial 𝓑) = ((polynomial_basis_matrix 𝓑).map ψ).det := by
    rw [adjoin_polynomial, RingHom.map_det, RingHom.mapMatrix_apply]
  change (polynomial_basis_matrix 𝓑).adjugate.map ψ = ψ (adjoin_polynomial 𝓑) • adjoin_basis_matrix 𝓑
  rw [hadj, dif_105]
  calc ((polynomial_basis_matrix 𝓑).map ψ).adjugate = ((polynomial_basis_matrix 𝓑).map ψ).adjugate * ((polynomial_basis_matrix 𝓑).map ψ * adjoin_basis_matrix 𝓑) := by
        rw [show (polynomial_basis_matrix 𝓑).map ψ * adjoin_basis_matrix 𝓑 = 1 from evaluated_matrix_mul_eq_one 𝓑, Matrix.mul_one]
    _ = ((polynomial_basis_matrix 𝓑).map ψ).det • adjoin_basis_matrix 𝓑 := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

theorem adjoin_element_ne_zero : adjoin_polynomial 𝓑 ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (evaluated_matrix_mul_eq_one 𝓑)
  rw [Matrix.det_mul, Matrix.det_one, ← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    show (polynomial_basis_matrix 𝓑).det = adjoin_polynomial 𝓑 from rfl, h, map_zero, zero_mul] at h1
  exact zero_ne_one h1

theorem det_smul_dual_eq_sum (l' : Fin (𝓑.m + 1)) :
    aeval 𝓑.t (adjoin_polynomial 𝓑) * 𝓑.dual l' = ∑ l, aeval 𝓑.t ((polynomial_basis_matrix 𝓑).adjugate l l') * 𝓑.ω l := by
  conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := congrFun (congrFun (trace_matrix_scaling 𝓑) l) l'
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [← map_aeval_simple_generator, ← map_aeval_simple_generator, h, Algebra.smul_def, ← mul_assoc, ← map_mul]
  rfl

end Reduced

section Element

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : Med_100 k K)

def coeff_auxiliary_monomial (c : 𝓑.sta_100 → k) (l : Fin (𝓑.m + 1)) : k[X] :=
  ∑ a : 𝓑.sta_100, C (c a) * X ^ (a.2 : ℕ) * (polynomial_basis_matrix 𝓑).adjugate l a.1

theorem denominator_mul_sum_eq_basis_expansion (c : 𝓑.sta_100 → k) :
    aeval 𝓑.t (adjoin_polynomial 𝓑) * ∑ a, c a • 𝓑.s a = ∑ l, aeval 𝓑.t (coeff_auxiliary_monomial 𝓑 c l) * 𝓑.ω l := by
  simp only [coeff_auxiliary_monomial, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := det_smul_dual_eq_sum 𝓑 a.1
  calc aeval 𝓑.t (adjoin_polynomial 𝓑) * (c a • 𝓑.s a)
      = (algebraMap k K (c a) * 𝓑.t ^ (a.2 : ℕ)) * (aeval 𝓑.t (adjoin_polynomial 𝓑) * 𝓑.dual a.1) := by
        rw [Corollaries_1.Curves_1.Med_100.s, Algebra.smul_def]; ring
    _ = _ := by
        rw [h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [map_mul, aeval_C, map_pow, aeval_X]
        ring

def polynomial_matrix (q : Fin (𝓑.m + 1) → k[X]) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] :=
  fun a b => ∑ l, q l * 𝓑.table l a b

theorem basis_expansion_mul_basis (q : Fin (𝓑.m + 1) → k[X]) (a : Fin (𝓑.m + 1)) :
    (∑ l, aeval 𝓑.t (q l) * 𝓑.ω l) * 𝓑.ω a = ∑ b, aeval 𝓑.t (polynomial_matrix 𝓑 q a b) * 𝓑.ω b := by
  simp only [polynomial_matrix, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, 𝓑.mul_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end Element

theorem charpoly_eval_zero_of_eigenvector {A F : Type*} [CommRing A] [Field F] {n : Type*} [Fintype n] [DecidableEq n]
    (f : A →+* F) (M : Matrix n n A) (z : F) (w : n → F) (hw : w ≠ 0)
    (h : ∀ a, z * w a = ∑ b, f (M a b) * w b) : M.charpoly.eval₂ f z = 0 := by
  rw [← eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨w, hw, funext fun a => ?_⟩
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.zero_apply, sub_eq_zero, h a]
  simp [Matrix.mulVec, dotProduct]

section Degrees

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : Med_100 k K) {D : ℕ}

theorem period_table_degree_le (hd : ∀ l, 𝓑.d l ≤ D) (l a b : Fin (𝓑.m + 1)) :
    (𝓑.table l a b).natDegree ≤ 2 * D := by
  by_cases h : 𝓑.table l a b = 0
  · simp [h]
  · have := 𝓑.transition_compatibility l a b h
    have := hd l
    have := hd a
    omega

theorem matrix_entry_degree_le_twice (hd : ∀ l, 𝓑.d l ≤ D) (l l' : Fin (𝓑.m + 1)) :
    (polynomial_basis_matrix 𝓑 l l').natDegree ≤ 2 * D := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_natCast, zero_add]
  exact period_table_degree_le 𝓑 hd l l' 0

theorem nat_degree_adjugate_entry_le (hd : ∀ l, 𝓑.d l ≤ D) (l l' : Fin (𝓑.m + 1)) :
    ((polynomial_basis_matrix 𝓑).adjugate l l').natDegree ≤ (𝓑.m + 1) * (2 * D) := by
  rw [Matrix.adjugate_apply]
  refine (nat_degree_det_le_card_mul _ fun i j => ?_).trans (by rw [Fintype.card_fin])
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact matrix_entry_degree_le_twice 𝓑 hd i j

theorem basis_denominator_degree_le (hd : ∀ l, 𝓑.d l ≤ D) : (adjoin_polynomial 𝓑).natDegree ≤ (𝓑.m + 1) * (2 * D) :=
  (nat_degree_det_le_card_mul _ fun i j => matrix_entry_degree_le_twice 𝓑 hd i j).trans (by rw [Fintype.card_fin])

theorem nat_degree_auxiliary_coeff_le (hd : ∀ l, 𝓑.d l ≤ D) {J : ℕ} (hj : ∀ a : 𝓑.sta_100, (a.2 : ℕ) ≤ J)
    (c : 𝓑.sta_100 → k) (l : Fin (𝓑.m + 1)) : (coeff_auxiliary_monomial 𝓑 c l).natDegree ≤ J + (𝓑.m + 1) * (2 * D) := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans (add_le_add ?_ ?_)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (hj a)
  · exact nat_degree_adjugate_entry_le 𝓑 hd l a.1

theorem multiplication_matrix_entry_degree_le (hd : ∀ l, 𝓑.d l ≤ D) {Q : ℕ} (q : Fin (𝓑.m + 1) → k[X])
    (hq : ∀ l, (q l).natDegree ≤ Q) (a b : Fin (𝓑.m + 1)) : (polynomial_matrix 𝓑 q a b).natDegree ≤ Q + 2 * D :=
  natDegree_sum_le_of_forall_le _ _ fun l _ =>
    natDegree_mul_le.trans (add_le_add (hq l) (period_table_degree_le 𝓑 hd l a b))

theorem degree_le_card_standard_monomials (l : Fin (𝓑.m + 1)) : 𝓑.d l ≤ Fintype.card 𝓑.sta_100 + 1 := by
  have h : 𝓑.d l - 1 ≤ Fintype.card 𝓑.sta_100 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.single_le_sum (f := fun l => 𝓑.d l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  omega

end Degrees

end intermediate_field_polynomial_condition_54

theorem intermediate_field_polynomial_condition_holds : intermediate_field_polynomial_condition_54 := by
  intro hS hF g m
  refine ⟨m + m * (g + m * (2 * (g + 1)) + 2 * (g + 1)) + m * (m * (2 * (g + 1))), ?_⟩
  intro k K _ _ _ _ hK hg t y ht hm hy hadj
  classical
  obtain ⟨𝓑, rfl, eval2_smul_of_is_homogeneous⟩ := hS k K hK t ht
  obtain ⟨-, hlo_136, -, hgen, -⟩ := hF k K 𝓑
  have hcard : Fintype.card 𝓑.sta_100 = g := by rw [← hg, hgen eval2_smul_of_is_homogeneous]
  have hmm : 𝓑.m + 1 = m := by rw [← hm, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  subst hmm
  have hd : ∀ l, 𝓑.d l ≤ g + 1 := fun l => hcard ▸ intermediate_field_polynomial_condition_54.degree_le_card_standard_monomials 𝓑 l
  have hj : ∀ a : 𝓑.sta_100, (a.2 : ℕ) ≤ g := fun a => by
    have := a.2.isLt
    have := hd a.1
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hlo_136 y hy)
  set Δ := intermediate_field_polynomial_condition_54.adjoin_polynomial 𝓑 with h_loc_24320
  set M := intermediate_field_polynomial_condition_54.polynomial_matrix 𝓑 (intermediate_field_polynomial_condition_54.coeff_auxiliary_monomial 𝓑 c) with h_arg_5284
  set G₀ := M.charpoly.comp (C Δ * X) with h_arg_2184
  have hΔ : Δ ≠ 0 := intermediate_field_polynomial_condition_54.adjoin_element_ne_zero 𝓑
  have hz : ∀ a, (aeval 𝓑.t Δ * y) * 𝓑.ω a = ∑ b, aeval 𝓑.t (M a b) * 𝓑.ω b := fun a => by
    rw [← hc, intermediate_field_polynomial_condition_54.denominator_mul_sum_eq_basis_expansion, intermediate_field_polynomial_condition_54.basis_expansion_mul_basis]
  have hχ := intermediate_field_polynomial_condition_54.charpoly_eval_zero_of_eigenvector (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom M _ (fun a => 𝓑.ω a)
    (fun h => by simpa [𝓑.pow_zero_eq] using congrFun h 0) hz
  have scaled_root_bound : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y = 0 := by
    rw [h_arg_2184, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X]
    exact hχ
  have h_loc_15898 : G₀.natDegree = 𝓑.m + 1 := by
    rw [h_arg_2184, natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_C_mul_X Δ hΔ,
      mul_one]
  have h_ne_zero_34 : G₀ ≠ 0 := fun h => by
    rw [h, natDegree_zero] at h_loc_15898
    omega
  have hcont : G₀.content ≠ 0 := fun h => h_ne_zero_34 (content_eq_zero_iff.1 h)
  have hsplit := eq_C_content_mul_primPart G₀
  refine ⟨G₀.primPart, ⟨ht, hadj, ?_, ?_, ?_⟩, ⟨?_, fun i => ?_⟩, isPrimitive_primPart _⟩
  · have h1 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y =
        aeval 𝓑.t G₀.content * G₀.primPart.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y := by
      conv_lhs => rw [hsplit]
      rw [eval₂_mul, eval₂_C]
      rfl
    rw [scaled_root_bound] at h1
    have h2 : aeval 𝓑.t G₀.content ≠ 0 := fun h => hcont (transcendental_iff.1 ht _ h)
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  · rw [natDegree_primPart, h_loc_15898]
    omega
  · rw [natDegree_primPart, h_loc_15898, hm]
  · rw [natDegree_primPart, h_loc_15898]
    omega
  · have co_mul_vec_eq_map_of_real_mul_vec : G₀.coeff i = G₀.content * G₀.primPart.coeff i := by
      conv_lhs => rw [hsplit]
      rw [coeff_C_mul]
    by_cases h0 : G₀.coeff i = 0
    · have : G₀.primPart.coeff i = 0 := by
        rw [h0] at co_mul_vec_eq_map_of_real_mul_vec
        exact (mul_eq_zero.1 co_mul_vec_eq_map_of_real_mul_vec.symm).resolve_left hcont
      simp [this]
    refine (natDegree_le_of_dvd ⟨G₀.content, by rw [co_mul_vec_eq_map_of_real_mul_vec, mul_comm]⟩ h0).trans ?_
    have hM : ∀ a b, (M a b).natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) := fun a b =>
      intermediate_field_polynomial_condition_54.multiplication_matrix_entry_degree_le 𝓑 hd _
        (intermediate_field_polynomial_condition_54.nat_degree_auxiliary_coeff_le 𝓑 hd hj c) a b
    have h_loc_7550 := intermediate_field_polynomial_condition_54.bivariate_degree_charpoly M hM
    rw [Fintype.card_fin] at h_loc_7550
    have hG := intermediate_field_polynomial_condition_54.bivariate_degree_comp_scale M.charpoly Δ h_loc_7550
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) i
    have h_le_6787 : Δ.natDegree ≤ (𝓑.m + 1) * (2 * (g + 1)) := intermediate_field_polynomial_condition_54.basis_denominator_degree_le 𝓑 hd
    calc (G₀.coeff i).natDegree
        ≤ (𝓑.m + 1) * (g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1)) + (𝓑.m + 1) * Δ.natDegree := hG
      _ ≤ (𝓑.m + 1) * (g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1)) +
            (𝓑.m + 1) * ((𝓑.m + 1) * (2 * (g + 1))) := by gcongr
      _ ≤ _ := by
        rw [add_assoc (𝓑.m + 1)]
        exact Nat.le_add_left _ _

end w_arith.tower_pairing_criterion
