import P.ExistsFiniteFiberOffExceptionalSet_M44565

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.InvariantOrthogonalityConditions
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical
variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K] [IsGalois L K] {R : Set (PadicComplexValuation L)} {l : ℕ}

theorem mem_add_subgroup_of_eq {M : Type} [AddGroup M] {H : AddSubgroup M} {a b : M} (e : a = b) (m : b ∈ H) : a ∈ H := e ▸ m
variable (L) in
def DifferentialGeneratingSystem (w : PadicComplexValuation K) : Prop := ∀ g : Gal(K/L), derivation_residue_set g w = w → g = 1
theorem lie_102 {w v : PadicComplexValuation K} (h : DifferentialGeneratingSystem L v) (e : exi_145 L w = exi_145 L v) : (∑ g : Gal(K/L), if derivation_residue_set g w = v then (1 : ℤ) else 0) = 1 := by
  obtain ⟨g, rfl⟩ := symmetric_transform_components e.symm
  refine (Finset.sum_eq_single g⁻¹ (fun a _ n => if_neg fun z => n (eq_inv_of_mul_eq_one_right (h (g * a) z))) (by simp)).trans (if_pos ?_)
  exact congrArg (derivation_residue_set · v) (mul_inv_cancel g)
theorem DifferentialGeneratingSystem.prime_condition_of_exponent_one {w : PadicComplexValuation K} (h : DifferentialGeneratingSystem L w) : action_order_condition (algebraMap L K) w := (exi_113 (L := L) w).elim fun _ e => InvariantOrthogonalityConditions.prime_condition_of_exponent_one ((e w rfl).trans (lie_102 h rfl))
omit [NumberField L] [NumberField K] [IsGalois L K] in
theorem all [FiniteDimensional L K] {σ : Gal(K/L)} (s : ∀ g, g ∈ Subgroup.zpowers σ) {P : Gal(K/L) → Prop} (a : P 1)
    (b : ∀ g, P g → P (σ * g)) (g : Gal(K/L)) : P g := by
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (s g)
  induction n with
  | zero => exact a
  | succ n ih => exact (congrArg P (pow_succ' σ n)).mpr (b _ ih)

def period_comparison_family (R S : Set (PadicComplexValuation L)) (Y T : AddSubgroup (ConvexEquivariantParametrization L)) : AddSubgroup (Isr_100 L) where
  carrier := {d | ∃ z ∈ Y, ∃ x ∈ T, ∀ v ∉ R, d v = valuation_pow_degree_le_of_total_degree_le v z + if v ∈ S then 0 else valuation_pow_degree_le_of_total_degree_le v x}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  add_mem' := fun ⟨z, a, x, b, e⟩ ⟨z', a', x', b', e'⟩ => ⟨z + z', add_mem a a', x + x', add_mem b b', fun v m => by
    rw [Finsupp.add_apply, e v m, e' v m, map_add, map_add]; split_ifs <;> ring⟩
  neg_mem' := fun ⟨z, a, x, b, e⟩ => ⟨-z, neg_mem a, -x, neg_mem b, fun v m => by
    rw [Finsupp.neg_apply, e v m, map_neg, map_neg]; split_ifs <;> ring⟩

theorem group_action_of_lie_data [IsTotallyComplex L] (p : l.Prime) (d : finrank L K = l) (f : R.Finite) (r : ∀ w : PadicComplexValuation K, exi_145 L w ∉ R → action_order_condition (algebraMap L K) w) :
    ∃ (k : ℕ) (H : AddSubgroup (Isr_100 L)), (∀ z ∈ V R k, exists_monic_division_degree_bound z ∈ H) ∧ (∀ v, l • .single v 1 ∈ H) ∧ (∀ v ∈ R, .single v 1 ∈ H) ∧
      (∀ w : PadicComplexValuation K, DifferentialGeneratingSystem L w → .single (exi_145 L w) 1 ∈ H) ∧ ∃ v, .single v 1 ∉ H := by
  have := Fact.mk p
  have c := (IsGalois.card_aut_eq_finrank L K).trans d
  have exists_residue_unit_generator := isCyclic_of_prime_card c
  obtain ⟨σ, s⟩ := exists_residue_unit_generator.exists_generator
  obtain ⟨W, k, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ := exists_column_choice_for_det_product K f
  obtain ⟨A, a1, a2⟩ := exists_finite_exceptional_valuation_set L
  obtain ⟨B, evr_100, blm_100⟩ := exists_finite_exceptional_valuation_set K
  obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ : ∃ S : Set (PadicComplexValuation L), S.Finite ∧ R ⊆ S ∧ A ⊆ S ∧ B ⊆ exi_145 L ⁻¹' S := ⟨R ∪ A ∪ exi_145 L '' B,
    (f.union a1).union (evr_100.image _), fun _ m => .inl (.inl m), fun _ m => .inl (.inr m), fun w m => .inr ⟨w, m, rfl⟩⟩
  have extend_matrix_subspace := local_contribution_bound_1 (algebraMap L K) s1
  let T : AddSubgroup (ConvexEquivariantParametrization L) := U Sᶜ ⊔ (sum_sq_norm_inner_matrix_mul_vec_eq (K := K) L).range ⊔ (W ⊓ U (exi_145 L ⁻¹' S)).comap (up K)
  let H := period_comparison_family R S ((V (exi_145 L ⁻¹' R) k).comap (up K)) T
  have n : ∀ (v : PadicComplexValuation K) (n : ℤ), (∀ w, exi_145 L w = exi_145 L v → (∑ g : Gal(K/L), if derivation_residue_set g w = v then 1 else 0) = n) →
      Finsupp.single (exi_145 L v) n ∈ H := fun v n h => by
    obtain ⟨y, e⟩ := exists_prescribed_valuations extend_matrix_subspace (fun w => if exi_145 L w ∈ R then 0 else Finsupp.single v 1 w) k
    obtain ⟨π, q⟩ := blm_100 (.single v 1)
    refine ⟨sum_sq_norm_inner_matrix_mul_vec_eq L y, by rw [AddSubgroup.mem_comap, normalized_weight_up]; exact sum_mem fun g _ => gaussian_twist_mem g fun w m => (e w (s2 m)).2 (if_pos m) w rfl, sum_sq_norm_inner_matrix_mul_vec_eq L (π - y),
      AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right ⟨_, rfl⟩), fun t m => ?_⟩
    obtain ⟨w, rfl⟩ := exists_residue_specialization_preimage (algebraMap L K) t
    have : Finsupp.single (exi_145 L v) n (exi_145 L w) = ∑ g : Gal(K/L), Finsupp.single v (1 : ℤ) (derivation_residue_set g w) := by
      by_cases z : exi_145 L w = exi_145 L v
      · rw [z, Finsupp.single_eq_same, ← h w z]
        exact Finset.sum_congr rfl fun g _ => by rw [Finsupp.single_apply]; exact if_congr eq_comm rfl rfl
      · rw [Finsupp.single_eq_of_ne z]
        exact (Finset.sum_eq_zero fun g _ => Finsupp.single_eq_of_ne fun q : derivation_residue_set g w = v => z (q ▸ (descent_invariant_under_residue_action w g).symm)).symm
    rw [this, ← (r w m).2, ← (r w m).2]
    split_ifs with z
    · rw [add_zero, valuation_sum_over_galois_group]
      exact Finset.sum_congr rfl fun g _ => ((e _ (show exi_145 L (derivation_residue_set g w) ∈ S from (descent_invariant_under_residue_action w g).symm ▸ z)).1.trans
        (if_neg (by rwa [descent_invariant_under_residue_action]))).symm
    · rw [← map_add, ← map_add, ← map_add, add_sub_cancel, valuation_sum_over_galois_group]
      exact Finset.sum_congr rfl fun g _ => (q _ fun t => z (Set.mem_of_eq_of_mem (descent_invariant_under_residue_action w g).symm (determinant_product_equations_of_pos t))).symm
  have n1 := fun w (h : DifferentialGeneratingSystem L w) => n w 1 fun _ => lie_102 h
  refine ⟨k, H, fun z m => ⟨z, lift_mem_preimage_filtration _ m, 0, zero_mem _, fun v _ => by simp [division_bound_eq_valuation_exponent]⟩, fun v => ?_, fun v m =>
    ⟨0, zero_mem _, 0, zero_mem _, fun t q => by simp [Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem m q).symm]⟩, n1,
    not_forall.1 fun top => ?_⟩
  · obtain ⟨w, rfl⟩ := exists_residue_specialization_preimage (algebraMap L K) v
    by_cases h : DifferentialGeneratingSystem L w
    · exact nsmul_mem (n1 w h) l
    obtain ⟨g, e⟩ := not_forall.1 h
    have x := all (fun _ => mem_zpowers_of_prime_card c (Classical.not_imp.1 e).2) (P := fun a => derivation_residue_set a w = w) (residue_action_one w)
      fun a q => by rw [derivation_residue_set_mul, (Classical.not_imp.1 e).1, q]
    rw [Finsupp.smul_single, nsmul_one]
    refine n w l fun t q => ?_
    obtain ⟨a, rfl⟩ := symmetric_transform_components q.symm
    simp only [x, if_true, Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card, c]
  have sum_vanishes_iff_on_uniqueness_sets : ∀ x, x ∈ T := fun x => by
    obtain ⟨z, a, y, b, e⟩ := gen (H := H) (d := (exists_monic_division_degree_bound x).filter (· ∉ S)) fun v _ => top v
    rw [show x = x - z - y + z + y by abel]
    refine add_mem (add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left fun v m => ?_))
      (AddSubgroup.mem_sup_right ⟨tez_100 a, fun w m => (em (exi_145 L w ∈ R)).elim (graded_piece_le a w) fun q => (vanishing_iff_residue_specialization _ w z).2 ?_⟩)) b
    · have := e v fun q => m (s2 q)
      rw [Finsupp.filter_apply_pos (· ∉ S) _ m, if_neg (show v ∉ S from m), division_bound_eq_valuation_exponent] at this
      rw [map_sub, map_sub, this]; ring
    · have := e _ q
      rwa [Finsupp.filter_apply_neg (· ∉ S) _ (not_not.2 m), if_pos (show exi_145 L w ∈ S from m), add_zero, eq_comm] at this
  let ρ := lie_representation_of_adjoint_generation L K
  have fx : ∀ c : ConvexEquivariantParametrization L, (ρ σ - 1) (up K c) = 0 := fun c => sub_eq_zero.2 (equivariant_parametrization_injective (σ.commutes _))
  have cyc : ∀ Y : AddSubgroup (ConvexEquivariantParametrization K), (∀ g : Gal(K/L), ∀ x ∈ Y, gaussian_twist_jet g x ∈ Y) → ∀ x, gaussian_twist_jet σ x - x ∈ Y → ∀ g : Gal(K/L), gaussian_twist_jet g x - x ∈ Y :=
    fun Y a x b => all s (mem_add_subgroup_of_eq (sub_self x) (zero_mem Y)) fun g q => mem_add_subgroup_of_eq
      (by rw [map_sub, sub_add_sub_cancel]; rfl) (add_mem (a σ _ q) b)
  have derivative_transformed_section : ∀ (Y : Set (PadicComplexValuation L)) x, gaussian_twist_jet σ x - x ∈ U (exi_145 L ⁻¹' Y) → ∃ e : Isr_100 L, ∀ w, exi_145 L w ∈ Y → exi_145 L w ∉ R → valuation_pow_degree_le_of_total_degree_le w x = e (exi_145 L w) :=
    fun Y x a => ⟨(exists_monic_division_degree_bound (sum_sq_norm_inner_matrix_mul_vec_eq L x)).mapRange (· / l) (Int.zero_ediv _), fun w m q => by
      rw [Finsupp.mapRange_apply, division_bound_eq_valuation_exponent, ← (r w q).2, normalized_weight_up, map_sum, Finset.sum_congr rfl fun g _ => sub_eq_zero.1
        ((map_sub _ _ _).symm.trans (cyc _ (fun g _ => gaussian_twist_jet_mem_preimage g) x a g w m)), Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, c, nsmul_eq_mul, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 p.ne_zero)]⟩
  have nN : ∀ y, (∑ g, ρ g) y = up K (sum_sq_norm_inner_matrix_mul_vec_eq L y) := fun y => (AddMonoidHom.finsetSum_apply _ _ _).trans (normalized_weight_up y).symm
  have o := (orderOf_eq_card_of_forall_mem_zpowers s).trans c
  obtain ⟨e1, -, e2⟩ := s_units_finite_and_rank extend_matrix_subspace
  have le : V (exi_145 L ⁻¹' S) k ≤ W ⊓ U (exi_145 L ⁻¹' S) := le_inf ((ScaledAdjointWitness (Set.preimage_mono s2) le_rfl).trans tez_100) graded_piece_le
  have H1 : U (exi_145 L ⁻¹' S)ᶜ ⊓ (∑ g, ρ g).ker ≤ (U (exi_145 L ⁻¹' S)ᶜ).map (ρ σ - 1 : AddMonoid.End (ConvexEquivariantParametrization K)) := fun x m => by
      have dot_product_singleton_words : (∑ g, ρ g) (-x) = 0 := by rw [map_neg, show (∑ g, ρ g) x = 0 from (AddSubgroup.mem_inf.1 m).2, neg_zero]
      rw [nN] at dot_product_singleton_words
      obtain ⟨y, q⟩ := groupCohomology.exists_div_of_norm_eq_one s (x := u (-x)) ((algebraMap L K).injective
        ((congrArg u dot_product_singleton_words).trans (map_one (algebraMap L K)).symm))
      obtain ⟨y, q⟩ : ∃ y : ConvexEquivariantParametrization K, gaussian_twist_jet σ y - y = x := ⟨.ofMul y, by
        rw [← neg_inj, neg_sub]; exact equivariant_parametrization_injective ((map_sub_eq_div_1 (.ofMul y) (gaussian_twist_jet σ (.ofMul y))).trans q)⟩
      obtain ⟨e, t⟩ := derivative_transformed_section Sᶜ y (mem_add_subgroup_of_eq q (AddSubgroup.mem_inf.1 m).1)
      obtain ⟨z, j⟩ := a2 e
      exact ⟨y - up K z, fun w v => by
        rw [map_sub, (r w fun i => v (s2 i)).2, j _ fun i => v (mul_vec_eq_zero_of_det_ne_zero i), t w v fun i => v (s2 i), sub_self],
        show (ρ σ - 1) (y - up K z) = x by rw [map_sub, fx, sub_zero]; exact q⟩
  have H2 : ∀ x, (ρ σ - 1) x ∈ W ⊓ U (exi_145 L ⁻¹' S) → ∃ e ∈ U (exi_145 L ⁻¹' S)ᶜ ⊓ (ρ σ - 1).ker, ∃ y,
      x - e - (∑ g, ρ g) y ∈ W ⊓ U (exi_145 L ⁻¹' S) := fun x m => by
      obtain ⟨z, q⟩ := analytic_tensor_entry x (cyc W twm_100 x m.1)
      obtain ⟨e, t⟩ := derivative_transformed_section S x m.2
      obtain ⟨y, j⟩ := exists_prescribed_valuations s1 (fun v => if v ∈ R then 0 else e v - valuation_pow_degree_le_of_total_degree_le v z) k
      have transform_germ_unique := lift_mem_preimage_filtration (algebraMap L K) (show y ∈ V R k from fun v i => (j v (s2 i)).2 (if_pos i) v rfl)
      obtain ⟨_, i, z₃, ite_102, i0⟩ := AddSubgroup.mem_sup.1 (sum_vanishes_iff_on_uniqueness_sets (z + y))
      obtain ⟨z₁, ist_101, _, ⟨z₂, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 i
      refine ⟨up K z₁, ⟨fun w v => (vanishing_iff_residue_specialization _ w _).2 (ist_101 _ v), fx z₁⟩, z₂, ?_⟩
      rw [nN, sub_sub, ← map_add, eq_sub_of_add_eq i0, map_sub, map_add,
        show x - (up K z + up K y - up K z₃) = up K z₃ - (up K z - x + up K y) by abel]
      refine sub_mem (AddSubgroup.mem_comap.1 ite_102) ⟨W.add_mem q (tez_100 transform_germ_unique), fun w v => (em (exi_145 L w ∈ R)).elim (invariant_period_coefficient (add_mem q (tez_100 transform_germ_unique)) w) fun i => ?_⟩
      rw [map_add, map_sub, (r w i).2, (r w i).2, t w v i, (j _ v).1, if_neg i]
      ring
  have key : finrank ℤ ↥(U (exi_145 L ⁻¹' S)ᶜ ⊓ (W ⊓ U (exi_145 L ⁻¹' S))) ≤
      l * finrank ℤ ↥(U (exi_145 L ⁻¹' S)ᶜ ⊓ (ρ σ - 1).ker ⊓ (W ⊓ U (exi_145 L ⁻¹' S))) := norm_kernel_descent p (D := ρ σ - 1) (N := ∑ g, ρ g) (E := U (exi_145 L ⁻¹' S)ᶜ) (V := W ⊓ U (exi_145 L ⁻¹' S)) (by
    rw [sub_add_cancel, ← IsCyclic.image_range_orderOf s, Finset.sum_image (by simpa using pow_injOn_Iio_orderOf), o]
    exact Finset.sum_congr rfl fun i _ => map_pow _ _ _) (by
    rw [mul_sub, mul_one, Finset.sum_mul, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => (map_mul ρ _ _).symm)
    (by rintro _ ⟨x, m, rfl⟩; exact AddSubgroup.sub_mem _ (gaussian_twist_jet_mem_preimage (R := Sᶜ) σ m) m)
    (fun x m => AddSubgroup.mem_inf.2 ⟨sub_mem (twm_100 σ x m.1) m.1, sub_mem (gaussian_twist_jet_mem_preimage σ m.2) m.2⟩) H1 H2
    fun z => (e2 k).1 (Nat.eq_zero_of_zero_dvd (z ▸ AddSubgroup.index_dvd_of_le (sup_le_sup_left le _)))
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := units_module_finite L
  obtain ⟨f1, f2⟩ := induced_homology_map (H := U .univ) (up (L := L) K)
  have := (finite_of_comp_injective (inf_le_left : U (exi_145 L ⁻¹' S)ᶜ ⊓ (W ⊓ U (exi_145 L ⁻¹' S)) ≤ _)).1
  have shifted_commutator_sandwich_eq_zero := ((e2 k).2.ge.trans (finite_of_comp_injective (inf_le_inf_left _ le)).2).trans (key.trans (Nat.mul_le_mul_left l ((finite_of_comp_injective (K := (U .univ).map (up K))
    fun x m => by
      obtain ⟨z, q⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) (u x)).2 fun g => congrArg u (sub_eq_zero.1
        (cyc ⊥ (fun g x q => (congrArg _ q).trans (map_zero _)) x m.1.2 g))
      obtain ⟨y, rfl⟩ : ∃ y : ConvexEquivariantParametrization L, up K y = x := ⟨mk z fun i => window_unit_ne_zero x (by rw [← q, i, map_zero]), equivariant_parametrization_injective q⟩
      refine ⟨y, fun v _ => ?_, rfl⟩
      obtain ⟨w, rfl⟩ := exists_residue_specialization_preimage (algebraMap L K) v
      exact (vanishing_iff_residue_specialization _ w _).1 ((em _).elim (m.2.2 w) (m.1.1 w))).2.trans (Nat.le.intro f2))))
  have mul_106 := (units_module_finite K).2 (isTotallyComplex_of_algebra L K)
  rw [← finrank_mul_finrank ℚ L K, d, ← mem_subfield_of_algebraic_sequence ‹_›] at mul_106
  nlinarith [p.two_le]

omit [IsGalois L K]
variable (l) in
abbrev EtaleChartExtension : AddSubgroup (ConvexEquivariantParametrization L) := (nsmulAddMonoidHom l).range
variable (l) in
def GermExpressionBound (a : ConvexEquivariantParametrization L) (v : PadicComplexValuation L) : Prop := ∃ c, eigenvalue_valuation_eq_of_integral_left_mul v (u (a - l • c) - 1) < eigenvalue_valuation_eq_of_integral_left_mul v l ^ l
theorem exists_subgroup_of_primitive_root [IsTotallyComplex L] (p : l.Prime) {ζ : L} (z : IsPrimitiveRoot ζ l) {a : ConvexEquivariantParametrization L} (n : a ∉ EtaleChartExtension l) (f : R.Finite)
    (r : ∀ v ∉ R, GermExpressionBound l a v ∨ eigenvalue_valuation_eq_of_integral_left_mul v l = 1 ∧ valuation_pow_degree_le_of_total_degree_le v a = 0) : ∃ (k : ℕ) (H : AddSubgroup (Isr_100 L)), V R k ⊔ EtaleChartExtension l ≤ H.comap exists_monic_division_degree_bound ∧
      (∀ d, l • d ∈ H) ∧ (∀ v, v ∈ R ∨ GermExpressionBound l a v → .single v 1 ∈ H) ∧ ∃ v, .single v 1 ∉ H := by
  have n' : ∀ b, b ^ l ≠ u a := fun b e => n ⟨mk b fun i => window_unit_ne_zero a (by rw [← e, i, zero_pow p.ne_zero]), equivariant_parametrization_injective ((character_nsmul _ _).trans e)⟩
  have i := X_pow_sub_C_irreducible_of_prime p n'
  have z' : (primitiveRoots l L).Nonempty := ⟨ζ, (mem_primitiveRoots p.pos).2 z⟩
  have := Fact.mk p
  obtain ⟨K, _, _, _, _, d, α, e⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K) (_ : IsGalois L K), finrank L K = l ∧
      ∃ α : K, α ^ l = algebraMap L K (u a) := ⟨(Polynomial.X ^ l - Polynomial.C (u a)).SplittingField, _, .of_module_finite L _, _,
    isGalois_of_isSplittingField_X_pow_sub_C z' i _, finrank_of_isSplittingField_X_pow_sub_C z' i _, _, rootOfSplitsXPowSubC_pow _ _⟩
  have c := (IsGalois.card_aut_eq_finrank L K).trans d
  have α0 : α ≠ 0 := fun q => window_unit_ne_zero (up K a) (e.symm.trans (by rw [q, zero_pow p.ne_zero]))
  have η : ∀ g : Gal(K/L), (α / g α) ^ l = 1 ∧ (g ≠ 1 → α / g α ≠ 1) := fun g => ⟨by
    rw [div_pow, ← map_pow, e, g.commutes, div_self ((map_ne_zero _).2 (window_unit_ne_zero a))], fun q t => by
    obtain ⟨b, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) α).2 (all (fun _ => mem_zpowers_of_prime_card c q) rfl
      fun h j => (congrArg g j).trans (eq_of_div_eq_one t).symm)
    exact n' b ((algebraMap L K).injective ((map_pow _ _ _).trans e))⟩
  have sp : ∀ w : PadicComplexValuation K, GermExpressionBound l a (exi_145 L w) → DifferentialGeneratingSystem L w := fun w ⟨b, q⟩ g t => by_contra fun j => by
    obtain ⟨m, m0, h, -⟩ := valuation_eq_ramification_mul (algebraMap L K) w
    have q := pow_lt_pow_left₀ q zero_le' m0
    rw [← map_pow _ _ l, ← h, ← h, map_sub, map_one, map_sub_eq_div_1, map_div₀, ← e, character_nsmul, map_pow, ← div_pow, map_pow, map_natCast, map_pow] at q
    obtain ⟨i, -, x, -⟩ := definable_coordinate_bounds _ (z.map_of_injective (algebraMap L K).injective) p.pos q
    have exists_uniform_exponent_for_matrix_coefficients : ∀ y, eigenvalue_valuation_eq_of_integral_left_mul w (g y) = eigenvalue_valuation_eq_of_integral_left_mul w y := fun y => ((action_order_of_ring_hom w g).1 y).trans (congrArg (eigenvalue_valuation_eq_of_integral_left_mul · y) t)
    have y := Valuation.map_sub_lt _ x ((exists_uniform_exponent_for_matrix_coefficients _).trans_lt x)
    rw [map_sub g, map_pow g, g.commutes, sub_sub_sub_cancel_right, show ∀ s : L, α / algebraMap L K s - g (α / algebraMap L K s) =
      (α / g α - 1) * g (α / algebraMap L K s) from fun s => by
        rw [map_div₀, g.commutes, sub_mul, one_mul, div_mul_div_cancel₀ ((map_ne_zero g).2 α0)], map_mul, exists_uniform_exponent_for_matrix_coefficients,
      valuation_eq_one_of_pow_eq_one_1 _ p.ne_zero (valuation_bound_of_derivation_basis _ (q.trans_le (pow_le_one' (valuation_nat_eq_prime_zpow _ l) l))), mul_one] at y
    exact y.not_ge (mem_zero_locus_iff _ p.ne_zero (η g).1 ((η g).2 j))
  obtain ⟨k, H, h1, h2, h3, h4, h5⟩ := group_action_of_lie_data p d f fun w m => (em (DifferentialGeneratingSystem L w)).elim DifferentialGeneratingSystem.prime_condition_of_exponent_one fun q => by
    obtain ⟨r1, r2⟩ := (r _ m).resolve_left fun j => q (sp w j)
    obtain ⟨g, t⟩ := not_forall.1 q
    have exists_uniform_exponent_for_matrix_coefficients : ∀ (h : Gal(K/L)) y, eigenvalue_valuation_eq_of_integral_left_mul w (h y) = eigenvalue_valuation_eq_of_integral_left_mul w y := all (fun _ => mem_zpowers_of_prime_card c (Classical.not_imp.1 t).2)
      (fun _ => rfl) fun h j y => (((action_order_of_ring_hom w g).1 _).trans (congrArg (eigenvalue_valuation_eq_of_integral_left_mul · _) (Classical.not_imp.1 t).1)).trans (j y)
    have v1 := valuation_eq_one_of_pow_eq_one_1 (eigenvalue_valuation_eq_of_integral_left_mul w) p.ne_zero ((congrArg _ e).trans (exists_finite_span_of_integral_generators.1 ((vanishing_iff_residue_specialization _ w a).2 r2)))
    obtain ⟨π, o⟩ := exists_prescribed_valuations (Set.finite_singleton w) 1 0
    obtain ⟨j, o'⟩ : ∃ j, ¬ eigenvalue_valuation_eq_of_integral_left_mul w (algebraMap L K (Algebra.trace L K (u π / α ^ j))) < eigenvalue_valuation_eq_of_integral_left_mul w (u π) := not_forall.1 fun x => by
      have := (eigenvalue_valuation_eq_of_integral_left_mul w).map_sum_lt (s := Finset.range l) (f := fun j => algebraMap L K (Algebra.trace L K (u π / α ^ j)) * α ^ j)
        (valuation_eigenvalue_ne_zero (window_unit_ne_zero π)) fun j _ => by rw [map_mul, map_pow, v1, one_pow, mul_one]; exact x j
      simp only [trace_eq_sum_automorphisms, Finset.sum_mul, map_div₀, map_pow, div_mul_eq_mul_div, mul_div_assoc, ← div_pow] at this
      rw [Finset.sum_comm, Finset.sum_eq_single 1 (fun h _ y => by
        rw [← Finset.mul_sum, (mul_eq_zero.1 ((geom_sum_mul _ l).trans (sub_eq_zero.2 (η h).1))).resolve_right
          (sub_ne_zero.2 ((η h).2 y)), mul_zero]) (by simp)] at this
      obtain ⟨m, -, h, -⟩ := valuation_eq_ramification_mul (algebraMap L K) w
      have := (congrArg _ (map_natCast _ l).symm).trans ((h l).trans ((congrArg (· ^ m) r1).trans (one_pow m)))
      simp_all
    have ist_100 := (not_lt.1 o').antisymm (by
      rw [trace_eq_sum_automorphisms]
      exact Valuation.map_sum_le _ fun h _ => by rw [exists_uniform_exponent_for_matrix_coefficients, map_div₀, map_pow, v1, one_pow, div_one])
    exact prime_condition_of_exponent_one (x := mk _ fun y => valuation_eigenvalue_ne_zero (window_unit_ne_zero π) (ist_100.trans (by rw [y, map_zero, map_zero]))) (valuation_exponent_eq_of_agree.2 (ist_100.symm.trans (valuation_exponent_eq_of_agree.1 (o w rfl).1)))
  have abv_100 := fun d => gen (H := H.comap (nsmulAddMonoidHom l)) (d := d) fun v _ => h2 v
  refine ⟨k, H, sup_le h1 (by rintro _ ⟨x, rfl⟩; exact mem_add_subgroup_of_eq (H := H) (map_nsmul exists_monic_division_degree_bound l x) (abv_100 _)), abv_100,
    fun v q => q.elim (h3 v) fun q => ?_, h5⟩
  obtain ⟨w, rfl⟩ := exists_residue_specialization_preimage (algebraMap L K) v
  exact h4 w (sp w q)

end finite_scale_index.InvariantOrthogonalityConditions
