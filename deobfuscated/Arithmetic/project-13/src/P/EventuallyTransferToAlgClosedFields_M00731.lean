import P.AssemblePadicTermsAppend_M84916
import P.ExistsTranslateDistSq_M62620

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)
open Matrix

namespace mem_of_admissible_residue_vanishing

variable {p : ℕ} [Fact p.Prime]

def eventually_transfer_to_alg_closed_fields {B : Type} [Fintype B] (ν : B → ℕ) (x : B → witt_vector_ring p) : prime_residue_space_3 p :=
  Finsupp.mapDomain ν (Finsupp.equivFunOnFinite.symm x)

def weighted_witt_matrix_condition {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (prime_residue_space_3 p))
    (M : Matrix B B (witt_vector_ring p)) : Prop :=
  ∀ x : B → witt_vector_ring p, eventually_transfer_to_alg_closed_fields ν x ∈ C → eventually_transfer_to_alg_closed_fields ν (M *ᵥ x) ∈ C

variable {B : Type} [Fintype B] {ν : B → ℕ}

theorem transfer_apply_of_injective_slot (hν : ν.Injective) (x : B → witt_vector_ring p) (b : B) : eventually_transfer_to_alg_closed_fields ν x (ν b) = x b := by
  rw [eventually_transfer_to_alg_closed_fields, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hν.injOn (Set.mem_univ b)]
  simp

theorem extend_eq_zero_of_not_mem_range (x : B → witt_vector_ring p) {l : ℕ} (hl : l ∉ Set.range ν) : eventually_transfer_to_alg_closed_fields ν x l = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hl

theorem coefficient_eq_zero_of_not_attained (x : B → witt_vector_ring p) {l : ℕ} (hl : ∀ b, ν b ≠ l) : eventually_transfer_to_alg_closed_fields ν x l = 0 :=
  extend_eq_zero_of_not_mem_range x (by rintro ⟨b, rfl⟩; exact hl b rfl)

theorem transfer_specialization (hν : ν.Injective) {w : prime_residue_space_3 p} {x : B → witt_vector_ring p} (h : ∀ b, w (ν b) = x b)
    (h' : ∀ l ∉ Set.range ν, w l = 0) : w = eventually_transfer_to_alg_closed_fields ν x := by
  ext l
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨b, rfl⟩ := hl
    rw [h, transfer_apply_of_injective_slot hν]
  · rw [h' l hl, extend_eq_zero_of_not_mem_range x hl]

theorem assemble_family_apply {m : ℕ} (a : weighted_polynomial_submodule_of_lattice_pairs p m) (l : ℕ) : assemble_polynomial_family a l = ((a l).val : witt_vector_ring p) := by
  simp [assemble_polynomial_family]

theorem assemble_polynomial_family_single {m : ℕ} (l : ℕ) (c : ZMod (p ^ (m + 1))) :
    assemble_polynomial_family (Finsupp.single l c) = Finsupp.single l (c.val : witt_vector_ring p) := by
  ext k
  rw [assemble_family_apply]
  by_cases h : l = k <;> simp [h]

theorem assemble_polynomial_family_basis {m : ℕ} (l : ℕ) : assemble_polynomial_family (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  rw [assemble_polynomial_family_single, ZMod.val_one, Nat.cast_one]

theorem fiber_action_update_index_pair {m : ℕ} (j : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (w : prime_residue_space_3 p) :
    fiber_action (update_index_pair j u) w = w + w j • assemble_polynomial_family (u.erase j) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  have key : ∀ l, assemble_polynomial_family ((update_index_pair j u).1 (lie_preservation_equations l)) =
      Finsupp.single l 1 + if l = j then assemble_polynomial_family (u.erase j) else 0 := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simp only [update_basis_eq_add_erase, ↓reduceIte]
      ext k
      rw [assemble_family_apply, Finsupp.add_apply, Finsupp.add_apply, assemble_family_apply]
      rcases eq_or_ne k l with rfl | hk
      · simp [ZMod.val_one]
      · simp [Ne.symm hk]
    · simp only [update_preserves_other_lie_equations u hl, hl, ↓reduceIte, add_zero, assemble_polynomial_family_basis]
  unfold fiber_action
  simp_rw [key, smul_add, smul_ite, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.sum_add, Finsupp.sum_single, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul]

theorem prime_pow_dvd_val_sub {m : ℕ} (c : ℤ) :
    (p : witt_vector_ring p) ^ (m + 1) ∣ (((c : ZMod (p ^ (m + 1))).val : ℕ) : witt_vector_ring p) - (c : witt_vector_ring p) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((c : ZMod (p ^ (m + 1))).val : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  simpa using (Int.castRingHom (witt_vector_ring p)).map_dvd h

omit [Fact p.Prime] in
theorem update_fixes_hyperplane {m j f : ℕ} {u : weighted_polynomial_submodule_of_lattice_pairs p m} (hu : u f = 0) : aeval_preserves_congruence (update_index_pair j u) (hyp 1 f) = hyp 1 f :=
  map_eq_of_mem_iff fun v => by
    rw [mem_hyp_one_iff_1, mem_hyp_one_iff_1, transvection_apply_1, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply]
    split_ifs <;> simp [hu]

theorem transvection_mul_vec_apply [DecidableEq B] (a b : B) (c : witt_vector_ring p) (x : B → witt_vector_ring p) (k : B) :
    (transvection a b c *ᵥ x) k = x k + if k = a then c * x b else 0 := by
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply,
      Pi.zero_apply]

variable {m : ℕ} {F : Finset ℕ} {C : Set (prime_residue_space_3 p)}

theorem matrix_action_congr_mod_prime_pow (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : prime_residue_space_3 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.SubmodulePreorder (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (witt_vector_ring p)} (hgh : ∀ a b, (p : witt_vector_ring p) ^ (m + 1) ∣ g a b - h a b)
    (hg : weighted_witt_matrix_condition ν C g) :
    weighted_witt_matrix_condition ν C h := by
  intro x hx
  refine hcong _ _ (hg x hx) (fun f hf => coefficient_eq_zero_of_not_attained _ (hF f hf))
    (fun f hf => coefficient_eq_zero_of_not_attained _ (hF f hf)) fun l => ?_
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨k, rfl⟩ := hl
    rw [transfer_apply_of_injective_slot hν, transfer_apply_of_injective_slot hν]
    simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.dvd_sum fun c _ => (hgh k c).mul_right _
  · rw [extend_eq_zero_of_not_mem_range _ hl, extend_eq_zero_of_not_mem_range _ hl, sub_zero]
    exact dvd_zero _

theorem residue_closure_of_moves [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : prime_residue_space_3 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.SubmodulePreorder (m + 1) v' → v' ∈ C)
    (homogeneous_component_mem_move : ∀ (g : fib_100 p m) (v : prime_residue_space_3 p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (lie_preservation_equations f) = lie_preservation_equations f ∧ aeval_preserves_congruence g (hyp 1 f) = hyp 1 f) → fiber_action g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : weighted_witt_matrix_condition ν C (transvection a b (c : witt_vector_ring p)) := by
  intro x hx
  have eva_108 : ν a ≠ ν b := hν.ne hab
  have h_mem_816 : ∀ f ∈ F, eventually_transfer_to_alg_closed_fields ν x f = 0 := fun f hf => coefficient_eq_zero_of_not_attained _ (hF f hf)
  have hm := homogeneous_component_mem_move (update_index_pair (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx h_mem_816 fun f hf =>
    ⟨update_preserves_other_lie_equations _ (hF f hf b).symm, update_fixes_hyperplane (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [fiber_action_update_index_pair, Finsupp.erase_single_ne eva_108.symm, assemble_polynomial_family_single, transfer_apply_of_injective_slot hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => coefficient_eq_zero_of_not_attained _ (hF f hf))
      fun l => ?_
  · simp [h_mem_816 f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [transfer_apply_of_injective_slot hν, transvection_mul_vec_apply, Finsupp.add_apply, transfer_apply_of_injective_slot hν,
          Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : witt_vector_ring p),
          ← mul_sub]
        exact (prime_pow_dvd_val_sub c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, extend_eq_zero_of_not_mem_range _ hl, extend_eq_zero_of_not_mem_range _ hl,
          Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hla]
      simp

theorem stabilizer_of_coordinate_scaling [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (eval_weighted_homogeneous_smul_1 : ∀ (a : ℕ) (t : (padic_matrix_set_transform p)ˣ) (v : prime_residue_space_3 p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : padic_matrix_set_transform p) * v a) ∈ C) (a : B) (t : (padic_matrix_set_transform p)ˣ) :
    weighted_witt_matrix_condition ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : padic_matrix_set_transform p)))) := by
  intro x hx
  have hs := eval_weighted_homogeneous_smul_1 (ν a) t _ hx (fun f hf => coefficient_eq_zero_of_not_attained _ (hF f hf)) fun h =>
      hF _ h a rfl
  convert hs using 1
  symm
  refine transfer_specialization hν (fun k => ?_) fun l hl => ?_
  · rw [Finsupp.update_apply, mulVec_diagonal, transfer_apply_of_injective_slot hν, transfer_apply_of_injective_slot hν]
    by_cases hk : k = a
    · subst hk
      simp
    · simp [hν.ne hk, Function.update_of_ne hk]
  · have hla : l ≠ ν a := by rintro rfl; exact hl ⟨a, rfl⟩
    simp [Finsupp.update_apply, hla, extend_eq_zero_of_not_mem_range _ hl]

end mem_of_admissible_residue_vanishing

open mem_of_admissible_residue_vanishing in
theorem prime_residue_finiteness : mem_of_admissible_residue_vanishing := by
  intro h_loc_14366 h_mem_2065 p _ m F C hint hcong homogeneous_component_mem_move eval_weighted_homogeneous_smul_1 v wed_100 h_loc_12629
  classical
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F ∪ v.support)
  have heF : e ∉ F := fun h => he (Finset.mem_union_left _ h)
  have exi_115 : v e = 0 := Finsupp.notMem_support_iff.1 fun h => he (Finset.mem_union_right _ h)
  let ν : Option v.support → ℕ := fun o => o.elim e Subtype.val
  have hν : ν.Injective := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact (Finsupp.mem_support_iff.1 hb ((show b = e from h.symm) ▸ exi_115)).elim
    · exact (Finsupp.mem_support_iff.1 ha ((show a = e from h) ▸ exi_115)).elim
    · exact congrArg some (Subtype.ext h)
  have hF : ∀ f ∈ F, ∀ b, ν b ≠ f := by
    rintro f hf (_ | ⟨a, ha⟩) rfl
    · exact heF hf
    · exact Finsupp.mem_support_iff.1 ha (h_loc_12629 _ hf)
  let w : Matrix Unit v.support (witt_vector_ring p) := fun _ l => v l
  have hw : IntegralDifferentialBasis w := by
    obtain ⟨analytic_at_of_local_condition, hlo_200⟩ := wed_100
    rw [IntegralDifferentialBasis, linearIndependent_unique_iff]
    intro h
    have h0 := congrFun h ⟨analytic_at_of_local_condition, Finsupp.mem_support_iff.2 hlo_200.ne_zero⟩
    exact (hlo_200.map WittVector.constantCoeff).ne_zero
        (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, height_bihomogeneous_le⟩ := h_mem_2065 p v.support Unit w hw
  have hQ := (h_loc_14366 p (m + 1) (Option v.support) (weighted_witt_matrix_condition ν C)
    (fun a b c hab => residue_closure_of_moves hν hF hcong homogeneous_component_mem_move hab c)
        (fun a t => stabilizer_of_coordinate_scaling hν hF eval_weighted_homogeneous_smul_1 a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x
        hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
    (fun g h hgh hg => matrix_action_congr_mod_prime_pow hν hF hcong hgh hg)).2 gᵀ (by rw [det_transpose, hg])
  set r : Option v.support := some (i ())
  have hbasis : eventually_transfer_to_alg_closed_fields ν (Pi.single r 1) ∈ C := by
    have hmem := hint (lie_preservation_equations (ν r)) ⟨transform_function_pair p m 0 (ν r), by simp [PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, swap_apply_generator]⟩
      fun f hf => Finsupp.single_eq_of_ne (hF f hf r).symm
    rw [assemble_polynomial_family_basis] at hmem
    convert hmem using 1
    symm
    refine transfer_specialization hν (fun k => ?_) fun l hl => ?_
    · by_cases hk : k = r
      · subst hk
        simp
      · rw [Finsupp.single_eq_of_ne (hν.ne hk), Pi.single_eq_of_ne hk]
    · exact Finsupp.single_eq_of_ne fun h => hl ⟨r, h.symm⟩
  convert hQ _ hbasis using 1
  rw [mulVec_single_one]
  refine transfer_specialization hν (fun k => ?_) fun l hl => ?_
  · rcases k with _ | l
    · simp [ν, exi_115, r, (height_bihomogeneous_le ()).1]
    · simp [ν, r, (height_bihomogeneous_le ()).2, w]
  · by_contra h
    exact hl ⟨some ⟨l, Finsupp.mem_support_iff.2 h⟩, rfl⟩

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace residue_span_estimate

variable {p m : ℕ} [Fact p.Prime]

open Classical in
def valuation_transfer_product {M : Fin_101.{0} (padic_matrix_set_transform p)} (L : weighted_polynomial_submodule_of_lattice_pairs p m → Sig_100 M) (D : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m → List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p) →
    (Moc_101 M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then valuation_transfer_product L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * valuation_transfer_product L D
          (v + l.1) u

variable {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

theorem bounded_degree_map_eq_of_sub_mem (D : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : X.exists_bounded_degree_map D v u =
    valuation_transfer_product X.arithmetic_function_family_of_intertwining D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [EquivariantPrimeFamily.exists_bounded_degree_map, valuation_transfer_product, ih]

theorem local_valuation_map_units {M M' : Fin_101.{0} (padic_matrix_set_transform p)} {Φ : M.toint_102.Hom M'.toint_102} (hΦ : Fin_101.is_measure_preserving Φ)
    (L : weighted_polynomial_submodule_of_lattice_pairs p m → Sig_100 M)
    (D : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    Units.map (loc_106 Φ).toMonoidHom (valuation_transfer_product L D v u) = valuation_transfer_product (fun w => Sig_100.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [valuation_transfer_product]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, Sig_100.map_104, Sig_100.map_104, ih]

theorem weighted_list_mem_of_subset {M : Fin_101.{0} (padic_matrix_set_transform p)} (L L' : weighted_polynomial_submodule_of_lattice_pairs p m → Sig_100 M) (g : fib_100 p m)
    (P : AddSubmonoid (weighted_polynomial_submodule_of_lattice_pairs p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, valuation_transfer_product L D v u = valuation_transfer_product L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v wed_100
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem wed_100 (hu l List.mem_cons_self)
    simp only [List.map_cons, valuation_transfer_product]
    split_ifs
    · exact ih v wed_100
    · rw [hL v wed_100, hL _ hl, ih _ hl, map_add]

theorem homogeneous_sum_map_equivariant (g : fib_100 p m) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : norm_sum_le_homogeneous_card (u.map fun l => (g.1 l.1, l.2)) =
    g.1 (norm_sum_le_homogeneous_card u) := by
  rw [norm_sum_le_homogeneous_card, norm_sum_le_homogeneous_card, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

theorem aggregate_mem_submodule {P : AddSubmonoid (weighted_polynomial_submodule_of_lattice_pairs p m)} {u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)} (h : ∀ l ∈ u, l.1 ∈ P) :
    norm_sum_le_homogeneous_card u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

theorem transform_eq_unit_smul_transport (D : ℕ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : X.exists_uniform_valuation_bound_of_is_algebraic D u =
    unit_action_hom (X.exists_bounded_degree_map D 0 u) • (X.arithmetic_function_family_of_intertwining (norm_sum_le_homogeneous_card u)).up := by
  have h := X.transport_action_compatibility D 0 u
  rwa [update_index_pair_identity, map_one, one_smul, zero_add] at h

theorem valuation_transfer_intertwining {M : Fin_101.{0} (padic_matrix_set_transform p)} {Φ : Ω.toint_102.Hom M.toint_102} (hΦ : Fin_101.is_measure_preserving Φ) (D : ℕ)
    (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    induced_element_map hΦ (X.exists_uniform_valuation_bound_of_is_algebraic D u) = unit_action_hom (valuation_transfer_product (fun w => Sig_100.map hΦ (X.arithmetic_function_family_of_intertwining w)) D 0 u) •
        (Sig_100.map hΦ (X.arithmetic_function_family_of_intertwining (norm_sum_le_homogeneous_card u))).up := by
  rw [transform_eq_unit_smul_transport, induced_map_units_smul, bounded_degree_map_eq_of_sub_mem, local_valuation_map_units]
  rfl

theorem induced_element_map_smul {M : Fin_101.{0} (padic_matrix_set_transform p)} {Φ : Ω.toint_102.Hom M.toint_102} (hΦ : Fin_101.is_measure_preserving Φ) (g : fib_100 p m)
    (x : Ω.F) :
    induced_element_map hΦ (X.a g • x) = induced_element_map ((X.act.action_measure_preserving g).comp hΦ) x :=
  Mri_100.ext (funext fun _ => rfl)

theorem induced_map_comp {M M' M'' : Fin_101.{0} (padic_matrix_set_transform p)} {Φ : M.toint_102.Hom M'.toint_102} {Ψ : M'.toint_102.Hom M''.toint_102}
    (hΦ : Fin_101.is_measure_preserving Φ) (hΨ : Fin_101.is_measure_preserving Ψ) (x : M.F) : induced_element_map (hΦ.comp hΨ) x =
        induced_element_map hΨ (induced_element_map hΦ x) :=
  Mri_100.ext (funext fun _ => rfl)

omit [Fact p.Prime] in
theorem fixed_of_two_coords_eq_zero {s : fib_100 p m} {i : ℕ} (hs : is_coordinate_automorphism s i) {w : weighted_polynomial_submodule_of_lattice_pairs p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have hlo_200 : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne hlo_200 hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e

theorem congruence_fixes_hyperplane {s : fib_100 p m} {i : ℕ} (hs : is_coordinate_automorphism s i) : aeval_preserves_congruence s (hyp 1 0) = hyp 1 i := by
  rw [congruence_hyp, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (lie_preservation_equations _) = lie_preservation_equations l
      rw [hs, Equiv.swap_apply_self]

theorem coordinate_automorphism_compatibility {M : Fin_101.{0} (padic_matrix_set_transform p)} {φ : Ω.toint_102.Hom M.toint_102} (hφ : Fin_101.is_measure_preserving φ)
    (z : WeightedIrreducibilityBounds p m → M.F)
    (hz : ∀ N, weighted_bound_condition N → induced_element_map hφ (X.ζ N) = z N) {s : fib_100 p m} {i : ℕ} (hs : is_coordinate_automorphism s i) {w : weighted_polynomial_submodule_of_lattice_pairs p m}
    (h0 : w 0 = 0) (hi : w i = 0) :
    induced_element_map ((X.act.action_measure_preserving s).comp hφ) (X.arithmetic_function_family_of_intertwining w).up = z (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i + w)) ∧
      induced_element_map ((X.act.action_measure_preserving s).comp hφ) (X.arithmetic_function_family_of_intertwining w).exi_145 = z (hyp 1 i) := by
  constructor
  · change induced_element_map _ (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + w.erase 0))) = _
    rw [← induced_element_map_smul, X.smul_zeta_eq s (.inl (Submodule.fg_span_singleton _)), map_span_eq_span_image, Set.image_singleton,
        map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), fixed_of_two_coords_eq_zero hs h0 hi, hs,
          Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change induced_element_map _ (X.ζ (hyp 1 0)) = _
    rw [← induced_element_map_smul, X.smul_zeta_eq s (.inr (FinitelySupportedSubmodules.hyp_stabilizer_finite_index 0)), congruence_fixes_hyperplane hs]
    exact hz _ (.inr (FinitelySupportedSubmodules.hyp_stabilizer_finite_index i))

omit [Fact p.Prime] in
theorem valuation_comparison_add (ι : ℕ ↪ ℕ) (a b : weighted_polynomial_submodule_of_lattice_pairs p m) : exists_valuation_comparison_family ι (a + b) = exists_valuation_comparison_family ι a + exists_valuation_comparison_family ι b := by
  funext ω
  simp [exists_valuation_comparison_family, PrimeLocalAnalysis.gram_form_eq_quadratic_of_sum, Finsupp.sum_add_index', add_mul]

def reindexed_coordinate_submonoid (h : configuration_permutation_subgroup) (g : fib_100 p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (weighted_polynomial_submodule_of_lattice_pairs p m) where
  carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι w) = exists_valuation_comparison_family ι (g.1 w)}
  add_mem' := by
    rintro a b ⟨a0, definable_formula_forall_of_reindex, h_arg_5615, h_arg_538, ha⟩ ⟨exi_122, bi, h_arg_2460, h_arg_5799, hb⟩
    refine ⟨by simp [a0, exi_122], by simp [definable_formula_forall_of_reindex, bi], by simp [h_arg_5615, h_arg_2460], by simp [h_arg_538, h_arg_5799], ?_⟩
    rw [map_add, valuation_comparison_add, valuation_comparison_add, ← ha, ← hb]
    rfl
  zero_mem' := by
    refine ⟨rfl, rfl, by simp, by simp, ?_⟩
    simp only [map_zero]
    funext ω
    simp [exists_valuation_comparison_family, PrimeLocalAnalysis.gram_form_eq_quadratic_of_sum]

end residue_span_estimate

open residue_span_estimate in
theorem residue_span_estimate_holds : residue_span_estimate := by
  intro h_mem_1333 h_arg_14167 p _ _ W _ D S U lam m hU hUI h_loc_852 ι Ω κ X φ hφ h_mem_2460 h g s i E u hs mul_vec_mem_kernel hu five_dimensional_bracket hfix
  let K := (X.act.action_measure_preserving s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ reindexed_coordinate_submonoid h g ι i := hu
  have hL : ∀ w ∈ reindexed_coordinate_submonoid h g ι i, Sig_100.map (K.comp (W.ratio_multiplier_eq h)) (X.arithmetic_function_family_of_intertwining w) =
      Sig_100.map K (X.arithmetic_function_family_of_intertwining (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, wed_100⟩
    obtain ⟨up, exi_145⟩ := coordinate_automorphism_compatibility X hφ _ h_mem_2460 hs h0 hi
    obtain ⟨up', h_loc_14549⟩ := coordinate_automorphism_compatibility X hφ _ h_mem_2460 hs hg0 hgi
    refine Sig_100.ext ?_ ?_
    · change induced_element_map (K.comp (W.ratio_multiplier_eq h)) (X.arithmetic_function_family_of_intertwining w).up = induced_element_map K (X.arithmetic_function_family_of_intertwining (g.1 w)).up
      rw [induced_map_comp K (W.ratio_multiplier_eq h), up, up']
      have e := h_arg_14167 p W D S U lam m hU hUI h_loc_852 ι h (lie_preservation_equations i + w) (lie_preservation_equations i + g.1 w) (m + 1)
        (primitive_of_coordinate_one (l := i) (by simp [hi])) (primitive_of_coordinate_one (l := i) (by simp [hgi])) le_rfl
        (by rw [valuation_comparison_add, valuation_comparison_add, ← wed_100]; exact congrArg (· + prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι w)) five_dimensional_bracket)
      rwa [gluing_at_succ, gluing_at_succ] at e
    · change induced_element_map (K.comp (W.ratio_multiplier_eq h)) (X.arithmetic_function_family_of_intertwining w).exi_145 = induced_element_map K (X.arithmetic_function_family_of_intertwining (g.1 w)).exi_145
      rw [induced_map_comp K (W.ratio_multiplier_eq h), exi_145, h_loc_14549]
      exact hfix _ (h_mem_1333 p W D S U lam m ι i hU hUI h_loc_852).2
  rw [induced_element_map_smul, induced_element_map_smul, show h • induced_element_map K (X.exists_uniform_valuation_bound_of_is_algebraic E u) = induced_element_map (K.comp (W.ratio_multiplier_eq h)) (X.exists_uniform_valuation_bound_of_is_algebraic E u) from
    Mri_100.ext (funext fun _ => rfl), valuation_transfer_intertwining, valuation_transfer_intertwining,
        weighted_list_mem_of_subset _ (fun w => Sig_100.map K (X.arithmetic_function_family_of_intertwining w)) g _ hL E u hu' 0
    (zero_mem _), map_zero,
    homogeneous_sum_map_equivariant, hL _ (aggregate_mem_submodule hu')]

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

end
