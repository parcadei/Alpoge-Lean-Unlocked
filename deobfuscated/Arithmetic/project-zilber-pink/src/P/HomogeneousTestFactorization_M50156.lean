module

public import P.ExtendedFamilyValue_M54139
import P.UpZero_M04920

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations
open Flat (half_support_integral)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem modular_relation_support_bound (hs : 0 ≤ s) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l,
    ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : half_support_integral (matrix_relation_of_modular_compatibility s t u k).y ≤ s + 4 * R := by
  have hy : ∀ v, dist ((matrix_relation_of_modular_compatibility s t u k).y v) (Sum.elim (fun _ => !₂[0, s]) (fun _ => 0) v) ≤ R := by
    rintro (l | l)
    · simpa [matrix_relation_of_modular_compatibility, dist_eq_norm] using ht l
    · simpa [matrix_relation_of_modular_compatibility, dist_eq_norm] using hu l
  have h2 : half_support_integral (Sum.elim (fun _ : t.L => (!₂[0, s] : double_block_equiv)) fun _ : u.L => (0 : double_block_equiv)) ≤ half_support_integral ![(!₂[0,
      s] : double_block_equiv), 0] :=
    half_support_integral_mono _ _ fun v => subset_convexHull ℝ _ (by rcases v with _ | _; exacts [⟨0,
        rfl⟩, ⟨1, rfl⟩])
  rw [half_support_integral_pair, dist_comm, FiniteMatrixFamilies_1.dist_zero_vertical hs] at h2
  have h1 : half_support_integral (matrix_relation_of_modular_compatibility s t u k).y ≤
      half_support_integral (Sum.elim (fun _ : t.L => (!₂[0, s] : double_block_equiv)) fun _ : u.L => (0 : double_block_equiv)) + Real.pi * R :=
    half_support_integral_le_add_pi_mul _ _ hR hy
  linarith [mul_le_mul_of_nonneg_right Real.pi_le_four hR]

omit [Fintype A] in
theorem Moc_101.norm_minor_derivative_le {a : ι → Moc_101 A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(eval_sum_elim_eq_algebra_map_mul a).d
    o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  · simpa [Moc_101.eval_sum_elim_eq_algebra_map_mul] using hR
  · exact h i l

variable (b : κ → Moc_101 A) (a : ι → Moc_101 A)

theorem homogeneous_test_factorization (s : ℝ) (m : Matrix κ ι ℚ) (z) : (homogeneous_zero_of_linear_tests s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (homogeneous_zero_of_linear_tests s b a fun _ _ => 1).T z := by
  simp only [homogeneous_zero_of_linear_tests, FiniteVariableFamily.up, matrix_relation_of_modular_compatibility, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rcases eq_or_ne (z (.inl none)) β.1 with hb | hb
  · rcases eq_or_ne (z (.inr none)) α.1 with ha | ha
    · rw [hb, ha]; split_ifs <;> ring
    · rw [Moc_101.configuration_zero_of_label_ne (z := fun l => z (.inr l)) ha]; ring
  · rw [Moc_101.configuration_zero_of_label_ne (z := fun l => z (.inl l)) hb]; ring

theorem homogeneous_test_restrict (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (homogeneous_zero_of_linear_tests s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (homogeneous_zero_of_linear_tests s b a fun _ _ => 1).T z = T z) :
    homogeneous_zero_of_linear_tests s b a m' = (homogeneous_zero_of_linear_tests s b a m).restrict_ultrascale T := by
  have e : homogeneous_zero_of_linear_tests s b a m' = (homogeneous_zero_of_linear_tests s b a m).restrict_ultrascale (homogeneous_zero_of_linear_tests s b a m').T := rfl
  rw [e]; congr 1; funext z; exact (homogeneous_test_factorization b a s m' z).trans (h z)

theorem combined_weight_eq_sub_log (s : ℝ) (m : Matrix κ ι ℚ) (z) : (homogeneous_zero_of_linear_tests s b a m).norm_sum_le_homogeneous_card z =
    (Moc_101.eval_sum_elim_eq_algebra_map_mul b).norm_sum_le_homogeneous_card (fun l => z (.inl l)) + (Moc_101.eval_sum_elim_eq_algebra_map_mul a).norm_sum_le_homogeneous_card (fun l => z (.inr l)) - s * Real.log
        (Fintype.card A) := by
  exact (FiniteVariableFamily.up_apply _ _ z).trans ((congrArg (· + -(s * Real.log (Fintype.card A)))
    (sum_transfer_norm_eq_add _ _ _ _ z)).trans (by ring))

theorem exponent_zero_matrix : (homogeneous_zero_of_linear_tests s b a 0).ex F G = 0 := by
  exact FiniteVariableFamily.ex_eq_zero_of_parameter_zero F G (funext fun z => by rw [homogeneous_test_factorization]; exact zero_mul _)

theorem matrix_ex_sum_le (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (homogeneous_zero_of_linear_tests s b a (∑ j, m j)).ex F G ≤ ∑ j, (homogeneous_zero_of_linear_tests s b a (m j)).ex F G := by
  have hV : half_support_integral (homogeneous_zero_of_linear_tests s b a 0).y ≤ G := by
    refine le_trans ?_ hG
    exact modular_relation_support_bound hs _ _ (fun _ _ => 0) hR (Moc_101.norm_minor_derivative_le hR hb) (Moc_101.norm_minor_derivative_le hR ha)
  have e : homogeneous_zero_of_linear_tests s b a (∑ j, m j) = (homogeneous_zero_of_linear_tests s b a 0).restrict_ultrascale (∑ j, (homogeneous_zero_of_linear_tests s b a (m j)).T) :=
    homogeneous_test_restrict b a s 0 _ _ fun z =>
      ((congrArg (· * _) (Matrix.sum_apply _ _ _ _)).trans (Finset.sum_mul _ _ _)).trans
        ((Finset.sum_congr rfl fun j _ => (homogeneous_test_factorization b a s (m j) z).symm).trans (Finset.sum_apply _
            _ _).symm)
  rw [e]
  exact FiniteVariableFamily.ex_sum_le_sum F (homogeneous_zero_of_linear_tests s b a 0) _ h0 hV

theorem exponent_row_restriction_le [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι
    → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (homogeneous_zero_of_linear_tests s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (homogeneous_zero_of_linear_tests s b a m).ex F s
        := by
  obtain rfl : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  let c : ∀ v, (homogeneous_zero_of_linear_tests s b a m).X v → M := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => default
  let S : Finset (homogeneous_zero_of_linear_tests s b a m).V := {.inl none, .inr none}
  have hc : (homogeneous_zero_of_linear_tests s b a m).variable_family_compatibility S c := by
    intro x hx u hu v wed_100
    have hm := h _ _ (left_ne_zero_of_mul ((homogeneous_test_factorization b a s m x).symm.trans_ne hx))
    have key : ∀ w ∈ S, w = .inl none ∨ w = .inr none := fun w hw =>
      (Finset.mem_insert.1 hw).imp_right Finset.mem_singleton.1
    rcases key u hu with rfl | rfl <;> rcases key v wed_100 with rfl | rfl
    exacts [rfl, hm, hm.symm, rfl]
  have hV : s ≤ half_support_integral fun v : S => (homogeneous_zero_of_linear_tests s b a m).y v := by
    have h2 := half_support_integral_mono ![(!₂[0, s] : double_block_equiv), 0] (fun v : S => (homogeneous_zero_of_linear_tests s b a m).y v) fun j =>
      subset_convexHull ℝ _ (by
        fin_cases j
        · exact ⟨⟨.inl none, Finset.mem_insert_self _ _⟩, by simp [homogeneous_zero_of_linear_tests, matrix_relation_of_modular_compatibility, FiniteVariableFamily.up, Moc_101.eval_sum_elim_eq_algebra_map_mul]⟩
        · exact ⟨⟨.inr none, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, by simp
            [homogeneous_zero_of_linear_tests, matrix_relation_of_modular_compatibility, FiniteVariableFamily.up, Moc_101.eval_sum_elim_eq_algebra_map_mul]⟩)
    rwa [half_support_integral_pair, dist_comm, FiniteMatrixFamilies_1.dist_zero_vertical hs.le] at h2
  refine le_of_eq_of_le (Finset.sum_congr rfl fun μ _ => ?_)
    (FiniteVariableFamily.fiber_ex_bound F _ S c hc (Finset.mem_insert_self (Sum.inl none) _) hs hV)
  congr 1
  exact homogeneous_test_restrict b a s m _ _ fun z => by
    have h2 := homogeneous_test_factorization b a s m z
    split_ifs with c1 c2 c2
    · exact h2.symm
    · exact absurd c1 c2
    · exact absurd c2 c1
    · exact zero_mul _

theorem exponent_column_restriction_le (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 →
    e ≤ ρ k + γ i)
    (hG : 0 < G) : (homogeneous_zero_of_linear_tests s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (homogeneous_zero_of_linear_tests s
        b a m).ex F G := by
  let g : ∀ v, (homogeneous_zero_of_linear_tests s b a m).X v → ℕ := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => 0
  have hg : ∀ x : (∀ v, (homogeneous_zero_of_linear_tests s b a m).X v), ∑ v, g v (x v) = ρ (x (.inl none)) + γ (x (.inr
      none)) := by
    intro x
    erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp [g]
  have hD := FiniteMatrixFamilies_1.polynomial_growth_weight_slice (homogeneous_zero_of_linear_tests s b a m) g e fun x hx => by
    rw [hg]; rw [homogeneous_test_factorization] at hx; exact h _ _ (left_ne_zero_of_mul hx)
  have e' : homogeneous_zero_of_linear_tests s b a (fun k i => if ρ k + γ i = e then m k i else 0) =
      (homogeneous_zero_of_linear_tests s b a m).restrict_ultrascale fun x => if ∑ v, g v (x v) = e then (homogeneous_zero_of_linear_tests s b a m).T x else 0 :=
    homogeneous_test_restrict b a s m _ _ fun z => by
      have h1 := hg z
      have h2 := homogeneous_test_factorization b a s m z
      simp only [h1]
      split_ifs
      exacts [h2.symm, zero_mul _]
  rw [e']; exact FiniteVariableFamily.PolynomialGrowthFiltration.ex_le_exp_mul F hD hG

omit [Fintype A] in
theorem Moc_101.combined_weight_up (c : ℝ) (z) : (eval_sum_elim_eq_algebra_map_mul fun i => (a i).up c).norm_sum_le_homogeneous_card z = (eval_sum_elim_eq_algebra_map_mul a).norm_sum_le_homogeneous_card z + c := by
  classical
  simp only [Moc_101.norm_sum_le_homogeneous_card]
  have h : ∀ l, (eval_sum_elim_eq_algebra_map_mul fun i => (a i).up c).wt l (z l) = (eval_sum_elim_eq_algebra_map_mul a).wt l (z l) + if l = none then c
      else 0 := by
    rintro (_ | _) <;> simp [Moc_101.eval_sum_elim_eq_algebra_map_mul, Moc_101.up]
  have hc : (∑ l : (eval_sum_elim_eq_algebra_map_mul fun i => (a i).up c).L, if l = none then c else 0) = c := by
    erw [Fintype.sum_option]; simpa using fun h => (h rfl).elim
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, hc]
  simp [Moc_101.eval_sum_elim_eq_algebra_map_mul]
  rfl

theorem matrix_ex_shift (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (homogeneous_zero_of_linear_tests s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (homogeneous_zero_of_linear_tests s b a m).ex F G := by
  have ht : ∀ x, (((homogeneous_zero_of_linear_tests s b a m).up (c + c')).reweight_variable_family ((homogeneous_zero_of_linear_tests s b a m).up (c + c')).y
      (fun v x => (homogeneous_zero_of_linear_tests s (fun k => (b k).up c) (fun i => (a i).up c') m).wt v x)
      (homogeneous_zero_of_linear_tests s (fun k => (b k).up c) (fun i => (a i).up c') m).wei_121).norm_sum_le_homogeneous_card x =
        ((homogeneous_zero_of_linear_tests s b a m).up (c + c')).norm_sum_le_homogeneous_card x := by
    intro x
    refine (combined_weight_eq_sub_log (fun k => (b k).up c) (fun i => (a i).up c') s m x).trans ?_
    refine Eq.trans ?_ (FiniteVariableFamily.up_apply (homogeneous_zero_of_linear_tests s b a m) (c + c') x).symm
    refine Eq.trans ?_ (congrArg (· + (c + c')) (combined_weight_eq_sub_log b a s m x).symm)
    erw [Moc_101.combined_weight_up, Moc_101.combined_weight_up]
    have key : ∀ P Q : ℝ, P + c + (Q + c') - s * Real.log (Fintype.card A) =
        P + Q - s * Real.log (Fintype.card A) + (c + c') := fun P Q => by ring
    exact key _ _
  exact (FiniteVariableFamily.exponent_reweight_eq F G _ _ _ ht).trans (FiniteVariableFamily.ex_up_eq_int_cast F _ _)

theorem matrix_relation_reindex (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (homogeneous_zero_of_linear_tests s b a m).labelled_configuration_relation (homogeneous_zero_of_linear_tests s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  classical
  have hl : matrix_relation_of_modular_compatibility s (Moc_101.eval_sum_elim_eq_algebra_map_mul b) (Moc_101.eval_sum_elim_eq_algebra_map_mul a) (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) =
      matrix_relation_of_modular_compatibility s ((Moc_101.eval_sum_elim_eq_algebra_map_mul b).exi_108 (Prod.map f id)) ((Moc_101.eval_sum_elim_eq_algebra_map_mul a).exi_108 (Prod.map e id))
        (fun β α => if β.2 = α.2 then m.submatrix f e β.1 α.1 else 0) := by
    symm; apply transfer_matrix_comparison; intro g
    refine Fintype.sum_equiv (Equiv.prodCongr f (Equiv.refl A)) _ _ fun β => ?_
    exact Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl A)) _ _ fun α => rfl
  unfold homogeneous_zero_of_linear_tests; rw [hl]
  exact FiniteVariableFamily.labelled_configuration_relation.up (FiniteVariableFamily.SiegelGeneratorStep.prime_degree_bounds_map_cast_int_matrix (pair_step_of_loc (Moc_101.product_local_reindex b f) (Moc_101.product_local_reindex a e) _)) _

theorem homogenization_reindex (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (homogeneous_zero_of_linear_tests s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (homogeneous_zero_of_linear_tests s b a m).ex F G := by
  have h := matrix_relation_reindex (b ∘ f) (a ∘ e) (s := s) (m.submatrix f e) e.symm f.symm
  simp [Function.comp_assoc, Matrix.submatrix_submatrix] at h
  exact FiniteVariableFamily.expectation_eq_of_mutual_relation F G h (matrix_relation_reindex b a m e f)

theorem exponent_mul_right_le (a' : ι' → Moc_101 A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').labelled_configuration_relation (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG :
        0 < G) :
    (homogeneous_zero_of_linear_tests s b a' (m * q)).ex F G ≤
      (homogeneous_zero_of_linear_tests s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  simp only [homogeneous_zero_of_linear_tests, FiniteVariableFamily.ex_up_eq_int_cast]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (matrix_relation_norm_bound F s _ a a' q h
    (fun (β : κ × A) (α : ι × A) => if β.2 = α.2 then m β.1 α.1 else 0) hR ha hG)) (Real.exp_pos
        _).le
  congr 2; funext β α; split_ifs <;> simp [Matrix.mul_apply, *]

theorem exponent_mul_left_le (b' : κ' → Moc_101 A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').labelled_configuration_relation (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG :
        0 < G) :
    (homogeneous_zero_of_linear_tests s b' a (p * m)).ex F G ≤
      (homogeneous_zero_of_linear_tests s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  classical
  simp only [homogeneous_zero_of_linear_tests, FiniteVariableFamily.ex_up_eq_int_cast, matrix_pairing_swap F G s (Moc_101.eval_sum_elim_eq_algebra_map_mul b'), matrix_pairing_swap F G s (Moc_101.eval_sum_elim_eq_algebra_map_mul b)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (matrix_relation_norm_bound F (-s) _ b b' (fun k k' => p k'
      k)
    (fun k k' hp => h k' k hp) (fun (α : ι × A) (β : κ × A) => if β.2 = α.2 then m β.1 α.1 else 0)
        hR hb hG))
    (Real.exp_pos _).le
  congr 2; funext α β; split_ifs <;> simp [Matrix.mul_apply, mul_comm, *]

open Classical in
private theorem matrix_unit_homogeneous_expansion (k : κ) (i : ι) (c : ℚ) : homogeneous_zero_of_linear_tests s b a (Matrix.single k i c) =
    (matrix_relation_of_modular_compatibility s ((Moc_101.eval_sum_elim_eq_algebra_map_mul b).exi_108 (Prod.mk k)) ((Moc_101.eval_sum_elim_eq_algebra_map_mul a).exi_108 (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  unfold homogeneous_zero_of_linear_tests
  congr 1
  symm
  apply transfer_matrix_comparison
  intro f
  simp only [Fintype.sum_prod_type, Matrix.single_apply, ite_mul, zero_mul, ite_and]
  rw [Fintype.sum_eq_single k fun x hx => by simp [Ne.symm hx]]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fintype.sum_eq_single i fun x hx => by simp [Ne.symm hx]]
  simp [Finset.sum_ite_eq]

open Classical in
theorem single_matrix_related_trace (k : κ) (i : ι) (c : ℚ) : (homogeneous_zero_of_linear_tests s b a (Matrix.single k i c)).labelled_configuration_relation (exi_114
    s (b k) (a i)) := by
  rw [matrix_unit_homogeneous_expansion]
  exact FiniteVariableFamily.labelled_configuration_relation.up (FiniteVariableFamily.labelled_configuration_relation.trans (matrix_relation_scalar_compatible _ _ _ _ _)
    (FiniteVariableFamily.SiegelGeneratorStep.prime_degree_bounds_map_cast_int_matrix (pair_step_of_loc (Moc_101.product_local_component b k) (Moc_101.product_local_component a i) _))) _

open Classical in
theorem trace_related_single_one (k : κ) (i : ι) : (exi_114 s (b k) (a i)).labelled_configuration_relation (homogeneous_zero_of_linear_tests s b a (Matrix.single
    k i 1)) := by
  rw [matrix_unit_homogeneous_expansion]
  simp only [one_mul]
  exact FiniteVariableFamily.labelled_configuration_relation.up (FiniteVariableFamily.SiegelGeneratorStep.prime_degree_bounds_map_cast_int_matrix (pair_step_of_loc (Moc_101.block_restriction_local b k) (Moc_101.block_restriction_local a i) _)) _

theorem matrix_ex_le_sum (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤
    R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (homogeneous_zero_of_linear_tests s b a m).ex F G ≤ ∑ k, ∑ i, (exi_114 s (b k) (a i)).ex F G := by
  classical
  have hm : m = ∑ p : κ × ι, Matrix.single p.1 p.2 (m p.1 p.2) := by
    rw [Fintype.sum_prod_type]; exact Matrix.matrix_eq_sum_single m
  calc (homogeneous_zero_of_linear_tests s b a m).ex F G
      ≤ ∑ p : κ × ι, (homogeneous_zero_of_linear_tests s b a (Matrix.single p.1 p.2 (m p.1 p.2))).ex F G := by
        conv_lhs => rw [hm]
        exact matrix_ex_sum_le F b a hs _ hR hb ha hG h0
    _ ≤ ∑ p : κ × ι, (exi_114 s (b p.1) (a p.2)).ex F G :=
        Finset.sum_le_sum fun p _ => FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (single_matrix_related_trace b a p.1 p.2 _) h0
    _ = _ := Fintype.sum_prod_type _

theorem trace_ex_shift (t u : Moc_101 A) (c c' : ℝ) :
    (exi_114 s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (exi_114 s t u).ex F G := by
  simp only [exi_114, matrix_relation_shift_add, FiniteVariableFamily.ex_up_eq_int_cast]; ring

end Ari_102.FiniteConfigurations
