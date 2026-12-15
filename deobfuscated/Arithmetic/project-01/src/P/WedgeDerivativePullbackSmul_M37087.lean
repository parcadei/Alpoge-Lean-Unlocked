import P.AffineRelationSystem_M41489
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.pair_indexed_matrix
end ValuedPolynomialAlgebra.pair_indexed_matrix
namespace AlgebraicCoordinates.pair_indexed_matrix
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.pair_indexed_matrix
variable [lie_coordinate_transform]
open MvPolynomial ValuedFieldExtensions_6 E291425 Matrix ValuedFieldExtensions_3 ArithmeticPolynomials_5
open Fintype (card)
noncomputable section
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images
theorem height_cons_one_le_sum {n : ℕ} (u : Fin n → base_field) : affineHeight_1 (Fin.cons 1 u : Fin (n + 1) → base_field) ≤ ∑ i, affineHeight_1 ![1, u i] := by
  induction n with
  | zero => exact ((congrArg affineHeight_1 (_root_.funext (Fin.cases rfl (·.elim0)) : (Fin.cons 1 u : Fin 1 → base_field) = _)).trans (affine_height_const 1)).le
  | succ n ih =>
    have := EmbeddingParameters.affine_height_comp_le (fun p : Fin 2 × Fin (n + 1) => ![1, u 0] p.1 * (Fin.cons 1 (Fin.tail u) : Fin (n + 1) → base_field) p.2)
      (Fin.cons (0, 0) (Fin.cons (1, 0) fun i : Fin n => (0, i.succ)) : Fin (n + 2) → _)
    rw [affine_height_tensor (fun e => one_ne_zero (congrFun e 0)) fun e => one_ne_zero (congrFun e 0)] at this
    rw [Fin.sum_univ_succ]
    exact ((congrArg affineHeight_1 (_root_.funext (Fin.cases (one_mul _).symm (Fin.cases (mul_one _).symm fun _ =>
      (one_mul _).symm)))).trans_le this).trans (add_le_add_right (ih _) _)
theorem wed_100 {n : ℕ} {u v : Fin n → base_field} (p : ∀ i, u i ≠ 0) (q : ∀ i, v i ≠ 0) :
    affineHeight_1 (fun i => (u i)⁻¹ * v i) ≤ ∑ j, ∑ i, affineHeight_1 ![v j * u i, u j * v i] := by
  cases n with
  | zero => exact ((congrArg affineHeight_1 (Subsingleton.elim _ _)).trans (affine_height_const 1)).le
  | succ n =>
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ => affine_height_nonneg_2 _) (Finset.mem_univ 0))
    rw [← affine_height_smul _ (div_ne_zero (p 0) (q 0))]
    refine ((EmbeddingParameters.affine_height_comp_le (Fin.cons 1 _ : Fin (n + 2) → base_field) Fin.succ).trans (height_cons_one_le_sum _)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [← affine_height_smul _ (mul_ne_zero (q 0) (p i))]
    have := p i
    have := q 0
    exact congrArg affineHeight_1 (_root_.funext (Fin.forall_fin_two.2 ⟨mul_one _, by simp; field_simp⟩))
variable {M κ δ k g g' e r : ℕ} {D : OrthogonalMatrixSplitting M κ δ} {H H' : OrthogonalTripotentDecomposition M base_field} {Y : Set (number_field_coordinates M)}
theorem lie_102 {m : Fin r → OrthogonalTripotentDecomposition M base_field} (h : ∀ l, (m l).IsHomogeneous e) (i : ∀ a : Fin r → base_field, ∑ l, C (a l) * m l ∈ D.I → a = 0) :
    r ≤ (e + 1) ^ (M + 1) := by
  simpa using (Fintype.linearIndependent_iff.2 fun a z => congrFun (i a (by
    rw [MvPolynomial.ext (∑ l, C (a l) * m l) 0 fun α => ?_]
    · exact zero_mem _
    by_cases d : α.degree = e
    · simpa [coeff_sum] using congrFun z fun i => ⟨α i, Nat.lt_succ_of_le (d ▸ α.le_degree i)⟩
    · exact (IsHomogeneous.sum _ _ _ fun l _ => (h l).C_mul _).coeff_eq_zero d)) : LinearIndependent base_field fun l
      (μ : Fin (M + 1) → Fin (e + 1)) => (m l).coeff (Finsupp.equivFunOnFinite.symm fun i => μ i)).fintype_card_le_finrank
theorem uniform_polynomial_criterion_mono (h : D.uniform_polynomial_criterion g H) (l : g ≤ g') : D.uniform_polynomial_criterion g' H := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem uniform_polynomial_criterion_add (h : D.uniform_polynomial_criterion g H) (h' : D.uniform_polynomial_criterion g' H') : D.uniform_polynomial_criterion (g + g') (H * H') :=
  let ⟨_, a, b⟩ := h.2; let ⟨_, c, d⟩ := h'.2
  ⟨fun m => (D.prime.mem_or_mem m).elim h.1 h'.1, _, add_le_add a c, b.mul d⟩
theorem uniform_polynomial_criterion_prod {ι : Type} [Fintype ι] {H : ι → OrthogonalTripotentDecomposition M base_field} (h : ∀ i, D.uniform_polynomial_criterion g (H i)) : D.uniform_polynomial_criterion (card ι * g) (∏ i, H i) := by
  choose e a b using fun i => (h i).2
  have := D.prime
  exact ⟨fun m => let ⟨i, _, m⟩ := Ideal.IsPrime.prod_mem_iff.1 m; (h i).1 m, _, Finset.sum_le_card_nsmul _ _ _ fun i _ => a i,
    .prod _ _ _ fun i _ => b i⟩
theorem uniform_polynomial_criterion_bind (h : D.uniform_polynomial_criterion g H) : D.uniform_polynomial_criterion (δ * g) (bind₁ D.F H) :=
  let ⟨_, a, b⟩ := h.2
  ⟨fun m => h.1 (Moc_101.prime_quotient_substitution_relations D.prime D.hom D.induced_element_map (by have := D.two; omega) D.maps D.nd m), _, Nat.mul_le_mul_left _ a, b.aeval _ D.induced_element_map⟩
theorem eval_bind_1 (x : number_field_coordinates M) : eval x (bind₁ D.F H) = eval (cont_diff_at_complex_linear_apply D.F x) H := aeval_bind₁ (R := base_field) x D.F H
theorem valuation_comparison_of_linear_forms {p : Fin r → OrthogonalTripotentDecomposition M base_field} (h : ∀ l, (p l).IsHomogeneous e) (i : ∀ a : Fin r → base_field, ∑ l, C (a l) * p l ∈ D.I → a = 0)
    (d : D.polynomial_ideal_point_set_condition k Y) (o : D.uniform_polynomial_criterion g H) (l : e + g ≤ k) :
    ∃ y : Fin r → number_field_coordinates M, (∀ i, y i ∈ Y ∧ eval (y i) H ≠ 0) ∧ (of fun i l => eval (y i) (p l)).det ≠ 0 := by
  obtain ⟨f, m, -, n⟩ := Submodule.exists_fun_fin_finrank_span_eq base_field ((fun x l => eval x (p l)) '' {x ∈ Y | eval x H ≠ 0})
  have t : Submodule.span base_field ((fun x l => eval x (p l)) '' {x ∈ Y | eval x H ≠ 0}) = ⊤ := by_contra fun t => by
    obtain ⟨φ, z, u⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 t)
    obtain ⟨x, a, b⟩ := d _ (uniform_polynomial_criterion_mono (uniform_polynomial_criterion_add (g := e) ⟨fun q => z (LinearMap.pi_ext' fun l => LinearMap.ext_ring (congrFun
      (i (fun l => φ (Pi.single l 1)) q) l)), e, le_rfl, .sum _ _ _ fun l _ => (h l).C_mul _⟩ o) l)
    rw [map_mul, mul_ne_zero_iff] at b
    refine b.1 (Eq.trans ?_ ((congrArg φ (pi_eq_sum_univ' fun l => eval x (p l)).symm).trans (u (Submodule.subset_span ⟨x, ⟨a, b.2⟩, rfl⟩))))
    simp only [map_sum, map_mul, eval_C, map_smul, smul_eq_mul, mul_comm]
  have c := (congrArg (fun V : Submodule base_field _ => Module.finrank base_field V) t).trans ((finrank_top _ _).trans (Module.finrank_fin_fun _))
  choose y a b using fun i => m (Fin.cast c.symm i)
  exact ⟨y, a, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 ((_root_.funext b).symm ▸
    n.comp _ (Fin.cast_injective c.symm) : LinearIndependent base_field fun i l => eval (y i) (p l)))).ne_zero⟩
variable (A : SplitLieQuotient D.I) {N : ℕ}
abbrev matrix_reindex_condition (N : ℕ) := (Σ a, Fin (A.r a)) ⊕ Option (Bool × Fin N)
def ψ (a : Fin 2) (z : number_field_coordinates M) (l : Fin (A.r a)) : base_field := eval z (A.P a l)
variable {A}
def exists_fraction_of_adjoin_eq (b : matrix_reindex_condition A N → number_field_coordinates M) (a : Fin 2) : Matrix (Fin (A.r a)) (Fin (A.r a)) base_field := of fun i => ψ A a (b (.inl ⟨a, i⟩))
def exists_monic_division_degree_bound (b : matrix_reindex_condition A N → number_field_coordinates M) (a : Fin 2) (t : Option (Bool × Fin N)) : Fin (A.r a) → base_field := (exists_fraction_of_adjoin_eq b a)ᵀ.adjugate *ᵥ ψ A a (b (.inr t))
theorem lifted_derivative_eq (b : matrix_reindex_condition A N → number_field_coordinates M) (a i t) : (of fun l => ψ A a (b (if l = i then .inr t else .inl ⟨a, l⟩))).det = exists_monic_division_degree_bound b a t i := by
  rw [exists_monic_division_degree_bound, ← cramer_eq_adjugate_mulVec, cramer_transpose_apply]
  exact congrArg det (Matrix.ext fun k l => by by_cases e : k = i <;> simp [exists_fraction_of_adjoin_eq, updateRow_apply, e])
structure Non_101 (m : Fin N → OrthogonalTripotentDecomposition M base_field) (b : matrix_reindex_condition A N → number_field_coordinates M) : Prop where
  fr : ∀ a, (exists_fraction_of_adjoin_eq b a)ᵀ.adjugate.det ≠ 0
  exists_monic_division_degree_bound : ∀ a t i, exists_monic_division_degree_bound b a t i ≠ 0
  im : ∀ s, b (.inr (some (true, s))) = cont_diff_at_complex_linear_apply D.F (b (.inr (some (false, s)))) ∧ D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (b (.inr (some (false, s))))
  exi_145 : (of fun s l => eval (b (.inr (some (false, s)))) (m l)).det ≠ 0
theorem eval_sum_elim_eq_algebra_map_mul {G G' j : ℕ} {m : Fin N → OrthogonalTripotentDecomposition M base_field} (h : ∀ l, (m l).IsHomogeneous e) (i : ∀ a : Fin N → base_field, ∑ l, C (a l) * m l ∈ D.I → a = 0)
    (ok : D.AffineRelationSystem k G) (le : A.e + A.r 0 + A.r 1 ≤ j) (o : D.uniform_polynomial_criterion g H) (l : e + (g + j * (j + 2) + δ * (g + j * (j + 2))) ≤ G)
    (l' : δ * G' ≤ G) :
    ∃ b : matrix_reindex_condition A N → number_field_coordinates M, Non_101 m b ∧ ∀ t, eval (b t) H ≠ 0 ∧ ∃ c : base_field, c • b t ∈ D.P G' := by
  have ana_103 := D.dist_le_of_approximates_linear ((Nat.le_mul_of_pos_left G' (two_pos.trans_le D.two)).trans l')
  have iA : ∀ a (c : Fin (A.r a) → base_field), ∑ l, C (c l) * A.P a l ∈ D.I → c = 0 := fun a c q => _root_.funext
    (Fintype.linearIndependent_iff.1 (A.ind a) c (Eq.trans (by
      simp only [C_mul', ← Ideal.Quotient.mkₐ_eq_mk base_field, map_sum, map_smul]) (Ideal.Quotient.eq_zero_iff_mem.2 q)))
  have := A.ne
  have := Nat.le_mul_of_pos_left (j + 2) (show 0 < j by omega)
  choose y mixed_anticommutator_eq_scaled_delta y2 using fun a => valuation_comparison_of_linear_forms (A.hom a) (iA a) ok.dense o (by omega)
  have f : ∀ a, (of fun i => ψ A a (y a i))ᵀ.adjugate.det ≠ 0 := fun a => by
    rw [det_adjugate, det_transpose]; exact pow_ne_zero _ (y2 a)
  have def_101 := uniform_polynomial_criterion_mono (uniform_polynomial_criterion_add o (uniform_polynomial_criterion_prod (g := j + 2) (H := fun t : Σ a, Fin (A.r a) =>
    ∑ l, C ((of fun i => ψ A t.1 (y t.1 i))ᵀ.adjugate t.2 l) * A.P t.1 l) fun t => ⟨fun q => f t.1 (det_eq_zero_of_row_eq_zero t.2
      (congrFun (iA _ _ q))), _, by omega, .sum _ _ _ fun l _ => (A.hom t.1 l).C_mul _⟩)) (g' := g + j * (j + 2))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simp; omega)) _)
  obtain ⟨x, x1, deformed_anticommutator⟩ := ok.dense _ (uniform_polynomial_criterion_mono def_101 (by omega))
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := valuation_comparison_of_linear_forms h i ok.dense (uniform_polynomial_criterion_add def_101 (uniform_polynomial_criterion_bind def_101)) l
  let w : Option (Bool × Fin N) → number_field_coordinates M := fun t => t.elim x fun t => cond t.1 (cont_diff_at_complex_linear_apply D.F (z t.2)) (z t.2)
  have tez_100 : ∀ t, eval (w t) _ ≠ 0 ∧ ∃ c : base_field, c • w t ∈ D.P G' := Option.forall.2 ⟨⟨deformed_anticommutator, 1, (one_smul base_field x).symm ▸ ana_103 x1⟩, Prod.forall.2
    (Bool.forall_bool.2 ⟨fun s => ⟨left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (map_zeta_ratio_inv_action s).2), 1, (one_smul base_field (z s)).symm ▸ ana_103 (map_zeta_ratio_inv_action s).1⟩,
      fun s => ⟨(eval_bind_1 _).symm.trans_ne (right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (map_zeta_ratio_inv_action s).2)), ok.next (D.dist_le_of_approximates_linear l' (map_zeta_ratio_inv_action s).1)⟩⟩)⟩
  simp only [map_mul, map_prod, map_sum, eval_C, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at tez_100
  exact ⟨Sum.elim (fun t => y t.1 t.2) w, ⟨f, fun a t i => (tez_100 t).1.2 ⟨a, i⟩ (Finset.mem_univ _), fun s => ⟨rfl, (map_zeta_ratio_inv_action s).1.2.1⟩, determinant_product_equations_of_fintype⟩,
    Sum.forall.2 ⟨fun t => ⟨(mixed_anticommutator_eq_scaled_delta _ _).2, 1, (one_smul base_field (y t.1 t.2)).symm ▸ ana_103 (mixed_anticommutator_eq_scaled_delta _ _).1⟩, fun t => ⟨(tez_100 t).1.1, (tez_100 t).2⟩⟩⟩
theorem value_direct_sum_ge_log_card {j n G' : ℕ} {Θ : ℝ} (K : CoordinateComplexityBounds D j n G' Θ) {B : Type} [Fintype B] [Nonempty B] {Q : (B → number_field_coordinates M) → Prop}
    (h : ∀ H, D.uniform_polynomial_criterion (card B ^ n * G') H → ∃ b, Q b ∧ ∀ t, eval (b t) H ≠ 0 ∧ ∃ c : base_field, c • b t ∈ D.P G') (l : ℕ) (u : l ≤ n) :
    ∃ b : Fin l → B → number_field_coordinates M, (∀ i, Q (b i)) ∧ ∀ s : Fin l → B, K.PairedRepresentationBounds l fun i => b i (s i) := by
  classical
  induction l with
  | zero => exact ⟨Fin.elim0, (·.elim0), fun s => (congrArg (K.PairedRepresentationBounds 0) (Subsingleton.elim _ _)).mp K.nil⟩
  | succ l ih =>
    obtain ⟨b, q, p⟩ := ih (Nat.le_of_succ_le u)
    choose H o v using fun s => K.snoc l u _ (p s)
    obtain ⟨b', q', p'⟩ := h _ (uniform_polynomial_criterion_mono (uniform_polynomial_criterion_prod o) (Nat.mul_le_mul_right _ (by
      simpa using Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_succ_le u))))
    refine ⟨Fin.snoc b b', Fin.lastCases (by simpa using q') (by simpa using q), fun s => ?_⟩
    obtain ⟨z, c, m⟩ := p' (s (.last l))
    have c0 : c ≠ 0 := fun t => m.1 (by rw [t, zero_smul])
    obtain ⟨e, -, d⟩ := (o (Fin.init s)).2
    rw [map_prod] at z
    convert K.smul _ _ (Fin.snoc 1 c⁻¹) (Fin.lastCases (by simpa using c0) (by simp)) (v _ _ m ((ValuationPullbackBounds.eval2_smul_of_is_homogeneous d c _).trans_ne
      (mul_ne_zero (pow_ne_zero _ c0) (Finset.prod_ne_zero_iff.1 z _ (Finset.mem_univ _))))) using 2 with i
    induction i using Fin.lastCases <;> simp [c0, Fin.init]
theorem paired_frame_bound_of_det (det : modular_matrix_condition_4) {j n G' : ℕ} {Θ : ℝ} (K : CoordinateComplexityBounds D j n G' Θ) (t0 : 0 ≤ Θ) {m : Fin N → OrthogonalTripotentDecomposition M base_field} {b : Fin n → matrix_reindex_condition K.A N → number_field_coordinates M}
    (q : ∀ l, Non_101 m (b l)) (p : ∀ s : Fin n → _, K.PairedRepresentationBounds n fun l => b l (s l)) (a t i i') :
    ∑ l, affineHeight_1 ![exists_monic_division_degree_bound (b l) a t i * exists_monic_division_degree_bound (b l) a none i', exists_monic_division_degree_bound (b l) a none i * exists_monic_division_degree_bound (b l) a t i'] ≤ 2 * j * (Θ + n * j) := by
  let ν : Fin 2 × Fin (K.A.r a) → matrix_reindex_condition K.A N := fun u => if u = (0, i) then .inr t else if u = (1, i') then .inr none else .inl ⟨a, u.2⟩
  have e : ∀ k, ν (0, k) = (if k = i then .inr t else .inl ⟨a, k⟩) ∧ ν (1, k) = (if k = i' then .inr none else .inl ⟨a, k⟩) ∧
      ν (Equiv.swap (0, i) (1, i') (0, k)) = (if k = i then .inr none else .inl ⟨a, k⟩) ∧
      ν (Equiv.swap (0, i) (1, i') (1, k)) = if k = i' then .inr t else .inl ⟨a, k⟩ := fun k =>
    ⟨by simp [ν], by simp [ν], by by_cases u : k = i <;> simp [ν, Equiv.swap_apply_def, u],
      by by_cases u : k = i' <;> simp [ν, Equiv.swap_apply_def, u]⟩
  have := det _ n (K.C a) (fun l u => ψ K.A a (b l (ν u))) (fun _ => Equiv.swap (0, i) (1, i')) Θ (K.det a) (fun l => by
    simp only [Fin.forall_fin_two, e, lifted_derivative_eq]
    exact ⟨⟨(q l).exists_monic_division_degree_bound _ _ _, (q l).exists_monic_division_degree_bound _ _ _⟩, (q l).exists_monic_division_degree_bound _ _ _, (q l).exists_monic_division_degree_bound _ _ _⟩) t0 fun u => K.ht _ (p fun l => ν (u l)) a
  simp only [Fin.prod_univ_two, e, lifted_derivative_eq] at this
  have r : (K.A.r a : ℝ) ≤ j := Nat.cast_le.2 ((Fin.forall_fin_two (p := fun a => K.A.r a ≤ j)).2 (by have := K.le; omega) a)
  exact this.trans (by gcongr)
theorem siegel_lattice_integrality (det : modular_matrix_condition_4) : CompatibleRealComplexCoordinates := fun M κ δ D k G ok j n G' Θ integral_matrix_hypotheses_transfer n0 hG t0 K => by
  classical
  obtain ⟨N, m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := ValuationPullbackBounds.exists_integer_basis_of_coeff_bound D.I (T 10 j)
  have := ok.le
  have le := K.le
  have hN : N ≤ T 13 j := (lie_102 m1 dot_product_singleton_words).trans (flat_local_transfer_1 3 10 (((Le.measure_singleton_eq_zero le_rfl).add Le.exists_exponential_counting_parameters).pow ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 10)).add Le.exists_exponential_counting_parameters)))
  obtain ⟨b, q, p⟩ := value_direct_sum_ge_log_card K (B := matrix_reindex_condition K.A N) (fun H o => eval_sum_elim_eq_algebra_map_mul m1 dot_product_singleton_words ok le o (le_trans (by
    have c : Le 7 (T 13 (j + n + G')) (card (matrix_reindex_condition K.A N) ^ n * G' + j * (j + 2)) := ((((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 13 (a := j))).add ((Le.mul Le.exists_exponential_counting_parameters
      (Le.measure_singleton_eq_zero (box_integer_coordinates hN))).add Le.exists_exponential_counting_parameters)).hei_100 (b := j + (2 * N + 1)) (by simp; omega)).pow (.measure_singleton_eq_zero (exists_alg_hom_of_relations 13))).mul (.measure_singleton_eq_zero (exists_alg_hom_of_relations 13))
        |>.add ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 13)).mul ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 13)).add Le.exists_exponential_counting_parameters))
    exact flat_local_transfer_1 10 13 ((Le.measure_singleton_eq_zero (box_integer_coordinates le_rfl)).add ((c.mono (k := 8)).add ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 13)).mul c)))) hG)
      (le_trans (flat_local_transfer_1 1 0 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0)).mul (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0)))) hG)) n le_rfl
  let S := fun l (u : Fin 2 × Bool × Fin N) => ∑ i, ∑ i', affineHeight_1 ![exists_monic_division_degree_bound (b l) u.1 (some u.2) i * exists_monic_division_degree_bound (b l) u.1 none i',
    exists_monic_division_degree_bound (b l) u.1 none i * exists_monic_division_degree_bound (b l) u.1 (some u.2) i']
  have n1 : (0 : ℝ) < n := Nat.cast_pos.2 n0
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  obtain ⟨l, -, s⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (f := fun l => ∑ u, S l u)
      (g := fun _ => (T 20 j : ℕ) * (Θ / n + 1)) (by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (j * (j * (2 * j * (Θ + n * j)))) fun u _ => ?_).trans ?_
    · have r : (K.A.r u.1 : ℝ) ≤ j := Nat.cast_le.2 ((Fin.forall_fin_two (p := fun a => K.A.r a ≤ j)).2 (by omega) _)
      rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_comm.trans_le (Finset.sum_le_card_nsmul _ _ _ fun i' _ =>
        paired_frame_bound_of_det det K t0 q p _ _ i i')).trans ?_
      simp only [Finset.card_fin, nsmul_eq_mul]
      gcongr
    · have a : Le 0 (T 13 j) j := .measure_singleton_eq_zero (exists_alg_hom_of_relations 13)
      have c : ((4 * N * (j * (j * (2 * j * (j + 1)))) : ℕ) : ℝ) ≤ (T 20 j : ℕ) := Nat.cast_le.2 (flat_local_transfer_1 5 13 ((Le.mul Le.exists_exponential_counting_parameters (.measure_singleton_eq_zero hN)).mul
        ((a.mono (k := 3)).mul ((a.mono (k := 2)).mul ((Le.mul Le.exists_exponential_counting_parameters a).mul (a.add Le.exists_exponential_counting_parameters))))))
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_left_comm (n : ℝ), mul_add (n : ℝ), mul_div_cancel₀ _ n1.ne']
      refine le_trans ?_ (mul_le_mul_of_nonneg_right c (by positivity))
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast
      have : 0 ≤ (N : ℝ) * j * j * j * (j * Θ + n) := by positivity
      nlinarith)
  refine ⟨K.A, fun a => diagonal (fun i => (exists_monic_division_degree_bound (b l) a none i)⁻¹) * (exists_fraction_of_adjoin_eq (b l) a)ᵀ.adjugate, Finset.univ.image fun s =>
    b l (.inr (some (false, s))), le, Finset.card_image_le.trans ((Finset.card_fin N).trans_le (box_integer_coordinates hN)), fun a => ?_, fun H o => ?_,
      Finset.forall_mem_image.2 fun t _ => ⟨((q l).im t).2, fun a z h => ?_⟩⟩
  · rw [det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero ((q l).exists_monic_division_degree_bound _ _ _)) ((q l).fr a)
  · by_contra! c
    obtain ⟨x, x1, -⟩ := ok.dense H (uniform_polynomial_criterion_mono o ((box_integer_coordinates le_rfl).trans hG))
    obtain ⟨i, deformed_anticommutator⟩ := Function.ne_iff.1 x1.1
    obtain ⟨e, e1, e2⟩ := o.2
    obtain ⟨a, w⟩ := ad_cube_apply_eq_ad_apply _ (Nat.sub_add_cancel e1 ▸ (isHomogeneous_X_pow i (T 10 j - e)).mul e2)
    obtain rfl := eq_zero_of_mulVec_eq_zero (q l).exi_145 (v := a) (_root_.funext fun t => by
      simpa [c _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)), eval_eq_zero_of_mapped_theta_vanishing, mulVec, dotProduct, mul_comm, aeval_eq_eval] using ((q l).im t).2 w)
    refine (D.prime.mem_or_mem (by simpa using w)).elim (fun h => deformed_anticommutator ?_) o.1
    simpa [eval_eq_zero_of_mapped_theta_vanishing] using x1.2.1 (D.prime.mem_of_pow_mem _ h)
  · obtain ⟨β, rfl⟩ : ∃ β, z = b l (.inr (some (β, t))) := h.elim (⟨false, ·⟩) fun h => ⟨true, h.trans ((q l).im t).1.symm⟩
    rw [← mulVec_mulVec]
    exact ((congrArg affineHeight_1 (_root_.funext (mulVec_diagonal _ _))).trans_le (wed_100 ((q l).exists_monic_division_degree_bound a none) ((q l).exists_monic_division_degree_bound a (some (β, t))))).trans
      ((Finset.single_le_sum (f := S l) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => affine_height_nonneg_2 _)
        (Finset.mem_univ (a, β, t))).trans s)
end
end AlgebraicCoordinates.pair_indexed_matrix
