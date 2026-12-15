import P.WeightedMatrixConditionDirectSum_M50401

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace modular_parameter_reduction

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def two_row_matrix {A : Type} [DecidableEq A] (a b : A) : Matrix Bool A ℤ :=
  Matrix.of fun β k => if k = (bif β then b else a) then 1 else 0

omit [Fact p.Prime] [NeZero p] in
theorem binary_residue_sum_eq {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} (Z : A → characteristic_locus → ZMod (p ^ n))
    (a b : A) :
    (fun β ω => ∑ k, ((two_row_matrix a b β k : ℤ) : ZMod (p ^ n)) * Z k ω) =
        binary_residue_family (Z a) (Z b) 0 := by
  funext β ω
  cases β <;> simp [two_row_matrix, binary_residue_family]

omit [NeZero p] in
theorem residue_basis_matrix_product {A : Type} [Fintype A] [DecidableEq A] {a b : A} (hab : a ≠ b)
    (y : witt_vector_ring p)
    (w : Matrix Unit A (witt_vector_ring p)) (ha : w () a = 1) (hb : w () b = y)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) :
    residue_basis_matrix y * (two_row_matrix a b).map (Int.cast : ℤ → witt_vector_ring p) = w := by
  ext u k
  obtain rfl : u = () := rfl
  by_cases hka : k = a
  · subst hka
    simp [Matrix.mul_apply, residue_basis_matrix, two_row_matrix, hab, ha]
  · by_cases residue_matrix_finset_property : k = b
    · subst residue_matrix_finset_property
      simp [Matrix.mul_apply, residue_basis_matrix, two_row_matrix, hka, hb]
    · simp [Matrix.mul_apply, residue_basis_matrix, two_row_matrix, hka, residue_matrix_finset_property, h0 k hka residue_matrix_finset_property]

omit [NeZero p] in
theorem lifted_field_basis_of_witt (y : witt_vector_ring p) : IntegralDifferentialBasis (residue_basis_matrix y) := by
  refine linearIndependent_unique_iff.2 fun h0 => ?_
  simpa [residue_basis_matrix] using congrFun h0 false

omit [Fact p.Prime] in
theorem binary_residue_uniformization {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {Z : A → characteristic_locus → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) : siegel_uniformization_1 fun ω β =>
             binary_residue_family (Z a) (Z b) 0 β ω := by
  have h := int_109.comp (PrimeLocalAnalysis.prime_condition_of_surjective (AddMonoidHom.pi fun β : Bool =>
    Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (bif β then b else a)) fun c =>
      ⟨fun k => if k = b then c true else if k = a then c false else 0, by
        funext β
        cases β <;> simp [hab]⟩)
  convert h using 1
  funext ω β
  cases β <;> simp [binary_residue_family]

def combine_prime_power_residues (o m : ℕ) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) : ZMod (p ^ (m + 1)) :=
  ((x.val + p ^ (o + 1) * v.val : ℕ) : ZMod (p ^ (m + 1)))

omit [Fact p.Prime] in
theorem combined_residue_lt_modulus {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    x.val + p ^ (o + 1) * v.val < p ^ (m + 1) := by
  have hx := ZMod.val_lt x
  have wed_100 : v.val + 1 ≤ p ^ (m - o) := ZMod.val_lt v
  calc x.val + p ^ (o + 1) * v.val < p ^ (o + 1) * (v.val + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ p ^ (o + 1) * p ^ (m - o) := Nat.mul_le_mul_left _ wed_100
    _ = p ^ (m + 1) := by rw [← pow_add]; congr 1; omega

omit [Fact p.Prime] in
theorem combine_prime_power_residues_val {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    (combine_prime_power_residues o m x v).val = x.val + p ^ (o + 1) * v.val := by
  rw [combine_prime_power_residues, ZMod.val_natCast, Nat.mod_eq_of_lt (combined_residue_lt_modulus h x v)]

theorem combined_residue_decomposition {o m : ℕ} (h : o ≤ m) :
    Function.Bijective fun definable_exists_coordinates : ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o)) =>
        combine_prime_power_residues o m definable_exists_coordinates.1 definable_exists_coordinates.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b e => ?_, ?_⟩
  · have e' := congrArg ZMod.val e
    simp only [combine_prime_power_residues_val h] at e'
    have pos : 0 < p ^ (o + 1) := pow_pos (Fact.out : p.Prime).pos _
    have h1 : a.1.val = b.1.val := by
      have := congrArg (· % p ^ (o + 1)) e'
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : a.2.val = b.2.val := by
      rw [h1] at e'
      exact Nat.eq_of_mul_eq_mul_left pos (by omega)
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add]
    congr 1
    omega

omit [NeZero p] in
theorem reduce_combined_residue {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (combine_prime_power_residues o m x v) = x := by
  rw [PrimeLocalAnalysis.dist_le_of_rare_residue_error, combine_prime_power_residues_val h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero,
    ZMod.natCast_zmod_val]

def characteristic_residue (p o m : ℕ) : characteristic_locus → ZMod (p ^ (m + 1)) := fun ω =>
  combine_prime_power_residues o m (PrimeLocalAnalysis.exists_geometric_bound_of_generators (p ^ (o + 1)) 0 ω)
    (ZMod.castHom (pow_dvd_pow p (by omega : m - o ≤ m + 1)) (ZMod (p ^ (m - o)))
        (PrimeLocalAnalysis.exists_geometric_bound_of_generators (p ^ (m + 1)) 2 ω))

omit [Fact p.Prime] [NeZero p] in
theorem prime_index_set_bound (o m : ℕ) :
    DependsOn (characteristic_residue p o m) (({PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (o + 1)) 0, PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) 2} :
        Finset prime_measure_index) : Set prime_measure_index) :=
  fun x y e => by
    simp only [characteristic_residue, PrimeLocalAnalysis.exists_geometric_bound_of_generators]
    rw [e _ (by simp), e _ (by simp)]

theorem depends_on_local_coordinates (q l : ℕ) :
    DependsOn (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l) (({PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq q l} : Finset prime_measure_index) : Set prime_measure_index) :=
  fun x y e => by
    simp only [PrimeLocalAnalysis.exists_geometric_bound_of_generators]
    rw [e _ (by simp)]

theorem disjoint_singleton_of_level_ne {q q' l l' : ℕ} (h : l ≠ l') :
    Disjoint ({PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq q l} : Finset prime_measure_index) {PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq q' l'} :=
  Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)

theorem prime_power_residue_uniformization {o m : ℕ} (h : o ≤ m) :
    siegel_uniformization_1 fun ω b => binary_residue_family (characteristic_residue p o m) (PrimeLocalAnalysis.exists_geometric_bound_of_generators (p ^ (m + 1)) 1) 0 b ω := by
  have two : ∀ k, 2 ≤ p ^ (k + 1) := fun k =>
    (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero k) p)
  have unit_of_sub_mem_nonunits : ∀ k l : ℕ, siegel_uniformization_1 (PrimeLocalAnalysis.exists_geometric_bound_of_generators (p ^ (k + 1)) l) := fun k l =>
    (PrimeLocalAnalysis.joint_iff_marginals_and_independence.1 (PrimeLocalAnalysis.uniformization_row_sum (two k) (σ := Unit)
        ⟨fun _ => l, fun _ _ _ => rfl⟩)).1 ()
  have h_ne_143 : siegel_uniformization_1 (PrimeLocalAnalysis.exi_114 (PrimeLocalAnalysis.exists_geometric_bound_of_generators (p ^ (o + 1)) 0)
      (PrimeLocalAnalysis.exists_geometric_bound_of_generators (p ^ (m + 1)) 2)) :=
    PrimeLocalAnalysis.uniform_pair_iff.2 ⟨unit_of_sub_mem_nonunits o 0, unit_of_sub_mem_nonunits m 2,
      PrimeLocalAnalysis.indep_of_disjoint_supports (depends_on_local_coordinates _ _) (depends_on_local_coordinates _ _)
          (disjoint_singleton_of_level_ne (by decide))⟩
  have szp_100 : siegel_uniformization_1 (PrimeLocalAnalysis.exi_114 (PrimeLocalAnalysis.exi_114 (PrimeLocalAnalysis.exists_geometric_bound_of_generators (p ^ (o + 1)) 0)
      (PrimeLocalAnalysis.exists_geometric_bound_of_generators (p ^ (m + 1)) 2))
      (PrimeLocalAnalysis.exists_geometric_bound_of_generators (p ^ (m + 1)) 1)) :=
    PrimeLocalAnalysis.uniform_pair_iff.2 ⟨h_ne_143, unit_of_sub_mem_nonunits m 1, PrimeLocalAnalysis.indep_of_disjoint_supports
      (PrimeLocalAnalysis.FiniteMeasureModels.depends_on_pair_union (depends_on_local_coordinates _ _) (depends_on_local_coordinates _ _))
          (depends_on_local_coordinates _ _)
      (Finset.disjoint_union_left.2 ⟨disjoint_singleton_of_level_ne (by decide), disjoint_singleton_of_level_ne (by decide)⟩)⟩
  have hd : p ^ (m - o) ∣ p ^ (m + 1) := pow_dvd_pow p (by omega)
  let φ : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m + 1))) × ZMod (p ^ (m + 1)) →+
      (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) :=
    ((AddMonoidHom.id _).prodMap (ZMod.castHom hd (ZMod (p ^ (m - o)))).toAddMonoidHom).prodMap
        (AddMonoidHom.id _)
  have hφ : Function.Surjective φ := by
    rintro ⟨⟨x, v⟩, w⟩
    obtain ⟨u, rfl⟩ := ZMod.castHom_surjective hd v
    exact ⟨((x, u), w), rfl⟩
  let e : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) ≃
      (Bool → ZMod (p ^ (m + 1))) :=
    ((Equiv.ofBijective _ (combined_residue_decomposition h)).prodCongr (Equiv.refl _)).trans
        (Equiv.boolArrowEquivProd _).symm
  have hu := (szp_100.comp (PrimeLocalAnalysis.prime_condition_of_surjective φ hφ)).comp (PrimeLocalAnalysis.uniform_fibers_of_equiv e)
  convert hu using 1
  funext ω b
  cases b <;> simp [binary_residue_family, characteristic_residue, φ, e]

end modular_parameter_reduction

open modular_parameter_reduction in
theorem modular_parameter_reduction_holds : modular_parameter_reduction := by
  intro hS p _ _ W _ D S U lam m hU hI ok o ho ξ coordinate_values hξ h_loc_11991 A _ _ Z w int_109 _ h_loc_17243
  obtain ⟨a, b, c, t, hab, ha, hb, h0⟩ := h_loc_17243
  set y := (p : witt_vector_ring p) ^ c * WittVector.teichmuller p t
  have hm : o + 1 ≤ m + 1 := ho
  have hom : o ≤ m := Nat.lt_succ_iff.mp ho
  have aeval_factorization := residue_basis_matrix_product hab y w ha hb h0
  have hV : siegel_uniformization_1 fun ω β => binary_residue_family (Z a) (Z b) 0 β ω := binary_residue_uniformization int_109 hab
  have h_loc_12931 : siegel_uniformization_1 fun ω α => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω) :=
      uniformization_reduce_pow int_109 (k := fun _ => o + 1) fun _ => hm
  have hVr : siegel_uniformization_1 fun ω β => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (binary_residue_family (Z a) (Z b) 0 β ω) :=
    uniformization_reduce_pow hV (k := fun _ => o + 1) fun _ => hm
  have e1 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ (binary_residue_family (Z a) (Z b) 0) (residue_basis_matrix y) (Pi.single ((), ⟨o, ho⟩) 1) := by
    have e := hξ.2.pull Z (two_row_matrix a b) (residue_basis_matrix y) (Pi.single ((), ⟨o, ho⟩) 1) int_109
      (by convert hV using 1; funext ω β; exact congrFun (congrFun (binary_residue_sum_eq Z a b) β) ω)
          (lifted_field_basis_of_witt y)
    rw [binary_residue_sum_eq, aeval_factorization] at e
    exact e.symm
  have e2 : coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      coordinate_values (fun β ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (binary_residue_family (Z a) (Z b) 0 β ω)) (residue_basis_matrix y)
        (Pi.single ((), Fin.last o) 1) := by
    have hr : binary_residue_family (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z a ω))
        (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z b ω)) 0 =
        fun β ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (binary_residue_family (Z a) (Z b) 0 β ω) := by
      funext β ω
      cases β <;> simp [binary_residue_family]
    have e := h_loc_11991.2.pull (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω)) (two_row_matrix a b) (residue_basis_matrix y)
      (Pi.single ((), Fin.last o) 1) h_loc_12931
      (by
        convert hVr using 1
        funext ω β
        exact (congrFun (congrFun (binary_residue_sum_eq (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω)) a b) β)
            ω).trans
          (congrFun (congrFun hr β) ω))
      (lifted_field_basis_of_witt y)
    rw [binary_residue_sum_eq, aeval_factorization, hr] at e
    exact e.symm
  rw [e1, e2]
  let ι : ℕ ↪ ℕ := Function.Embedding.refl ℕ
  have pair_eq_code_of_equality : exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) = PrimeLocalAnalysis.exists_geometric_bound_of_generators (p ^ (o + 1)) 0 := PrimeLocalAnalysis.gram_single_eq ι 0
  have f1 : exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) = PrimeLocalAnalysis.exists_geometric_bound_of_generators (p ^ (m + 1)) 1 := PrimeLocalAnalysis.gram_single_eq ι 1
  have H2 : siegel_uniformization_1 fun ω β => binary_residue_family (characteristic_residue p o m) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 β ω := by
    rw [f1]
    exact prime_power_residue_uniformization hom
  obtain ⟨g, hg⟩ := PrimeLocalAnalysis.conj' H2.1 hV.1 (PrimeLocalAnalysis.FiniteMeasureModels.uniformizations_equivalent H2 hV)
  have back : ∀ β ω, binary_residue_family (characteristic_residue p o m) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 β (g.1.symm ω) =
      binary_residue_family (Z a) (Z b) 0 β ω :=
    fun β ω => congrFun (congrFun hg ω) β
  have H1 : (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (characteristic_residue p o m ω)) = exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) := by
    funext ω
    rw [pair_eq_code_of_equality]
    exact reduce_combined_residue hom _ _
  have h_exists_213 : ∃ I : Finset prime_measure_index, signed_matrix_term p m ι 1 ∉ I ∧ DependsOn (characteristic_residue p o m) (I : Set prime_measure_index) :=
    by
    refine ⟨_, fun hmem => ?_, prime_index_set_bound o m⟩
    rcases Finset.mem_insert.1 hmem with e | e
    · have e' : (1 : ℕ) = 0 := congrArg Prod.snd e
      omega
    · have e' : (1 : ℕ) = 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
      omega
  have h_loc_20422 : siegel_uniformization_1 fun ω β => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1)
      (binary_residue_family (characteristic_residue p o m) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 β ω) :=
    uniformization_reduce_pow H2 (k := fun _ => o + 1) fun _ => hm
  have bracket_quadratic_form_le := hξ.2.modular_action_equivariance (binary_residue_family (characteristic_residue p o m) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0) (residue_basis_matrix y)
      (Pi.single ((), ⟨o, ho⟩) 1) g H2
    (lifted_field_basis_of_witt y)
  have definable_formula_exists_arrays := h_loc_11991.2.modular_action_equivariance (fun β ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1)
      (binary_residue_family (characteristic_residue p o m) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 β ω))
    (residue_basis_matrix y) (Pi.single ((), Fin.last o) 1) g h_loc_20422 (lifted_field_basis_of_witt y)
  have v1 : (fun β => prime_power_lift_condition_reindex g (binary_residue_family (characteristic_residue p o m) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 β)) =
      binary_residue_family (Z a) (Z b) 0 := by
    funext β ω
    exact back β ω
  have v2 : (fun β => prime_power_lift_condition_reindex g fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1)
      (binary_residue_family (characteristic_residue p o m) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 β ω)) =
      fun β ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (binary_residue_family (Z a) (Z b) 0 β ω) := by
    funext β ω
    exact congrArg (PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1)) (back β ω)
  rw [v1] at bracket_quadratic_form_le
  rw [v2] at definable_formula_exists_arrays
  refine (definable_formula_exists_arrays.symm.trans ?_).trans bracket_quadratic_form_le
  exact congrArg (g • ·) (hS p W D S U lam m hU hI ok o ho ξ coordinate_values ι
      (characteristic_residue p o m) c t hξ h_loc_11991 H1 h_exists_213 H2)

end w_arith.AllDegreesForm_1.ExactFibreBounds
