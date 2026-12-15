module

public import P.IndexedFamilyNormComparison_M85612
public import P.ExistsDerivativeOfVanishing_M31835

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
open Moc_101
open Flat (half_support_integral)
variable {A B M ι κ : Type} [Fintype M] [Fintype ι] [Fintype κ] (F : Flat) {s G R : ℝ}

theorem substitute_variable_estimate (a : FiniteVariableFamily) (v₀ : a.V) (c : a.X v₀ → M) [Nonempty M] (Y : M → FiniteVariableFamily) (hY : ∀ m, (Y
    m).T ≠ 0)
    (hR : 0 ≤ R) (hq : ∀ m v, dist ((Y m).y v) (a.y v₀) ≤ R) (hG : 0 < G) : (a.substitute_variable_family v₀ c Y).ex F
        G ≤
      (a.reweight_variable v₀ fun x => (Y (c x)).is_analytic_over_of_involution_preserving F).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card
          M) / G) := by
  classical
  have key := FiniteVariableFamily.fiber_family_bound F a {v₀}
    (Function.update (β := fun v => a.X v → M) (fun _ _ => Classical.arbitrary M) v₀ c)
    (fun _ _ u hu w hw => by rw [mem_singleton.1 hu, mem_singleton.1 hw]) (mem_singleton_self v₀) Y
        hY hG
  rw [Function.update_self] at key
  have hV : half_support_integral (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y
      p.2) ≤
      Real.pi * R := by
    refine (half_support_integral_le_add_pi_mul _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [half_support_integral_const, zero_add])
    rintro (⟨v, wed_100⟩ | ⟨m, v⟩)
    · simpa [mem_singleton.1 wed_100] using hR
    · exact hq m v
  have h0 := half_support_integral_nonneg fun v : ({v₀} : Finset a.V) => a.y v
  have hl := Real.log_natCast_nonneg (Fintype.card M)
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (FiniteVariableFamily.ex_nonneg ..))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hl) hG.le

open Classical in
def local_valuation_transfer_of_variable_family (Y : M → FiniteVariableFamily) : Moc_101 M where
  L := Σ m, (Y m).V
  X p := Option ((Y p.1).X p.2)
  T m := FiniteVariableFamily.partial_assignment_value (X := fun m => (Y m).X) m (Y m).T
  d p := (Y p.1).y p.2
  wt p o := o.elim 0 ((Y p.1).wt p.2)
  wei_121 := 0

def embed_matrix_family_coordinate (Y : M → FiniteVariableFamily) (m : M) (y : ∀ v, (Y m).X v) : ∀ p, (local_valuation_transfer_of_variable_family Y).X p :=
  fun p => exists_map_of_aeval_eq_zero_iff (fun m => endomorphism_base_change (Y m)) m y (some p)

theorem matrix_family_apply_eq_sum (Y : M → FiniteVariableFamily) (m : M) (z) : (local_valuation_transfer_of_variable_family Y).T m z = ∑ y, exists_bounded_eliminant_of_invariant_family (z = embed_matrix_family_coordinate Y m y) * (Y m).T y :=
    by
  have key := transfer_sum_apply (fun m => endomorphism_base_change (Y m)) (m, ()) fun | none => m | some p => z p
  refine ((ite_eq_left rfl).symm.trans key).trans (sum_congr rfl fun y _ => ?_)
  refine congrArg (exists_bounded_eliminant_of_invariant_family · * _) (propext ⟨fun h => funext fun p => congrFun h (some p), ?_⟩)
  rintro rfl
  funext o
  cases o <;> rfl

theorem matrix_family_weight_embedding (Y : M → FiniteVariableFamily) (m : M) (y) : (Y m).wei_121 + (local_valuation_transfer_of_variable_family Y).norm_sum_le_homogeneous_card (embed_matrix_family_coordinate Y m y) = (Y m).norm_sum_le_homogeneous_card y
    := by
  have h := Fintype.sum_option fun o => (eval_sum_elim_eq_algebra_map_mul fun m => endomorphism_base_change (Y m)).wt o (exists_map_of_aeval_eq_zero_iff _ m y o)
  refine Eq.trans ?_ (norm_initial_eq (a := fun m => endomorphism_base_change (Y m)) y)
  exact (add_assoc ..).symm.trans (congrArg (· + (0 : ℝ)) h.symm)

theorem combined_weight_up (a : ι → Moc_101 A) (g : ι → ℝ) (z) :
    (eval_sum_elim_eq_algebra_map_mul fun i => (a i).up (g i)).norm_sum_le_homogeneous_card z = (eval_sum_elim_eq_algebra_map_mul a).norm_sum_le_homogeneous_card z + g (z none) := by
  have h1 := Fintype.sum_option fun o => (eval_sum_elim_eq_algebra_map_mul fun i => (a i).up (g i)).wt o (z o)
  have h2 := Fintype.sum_option fun o => (eval_sum_elim_eq_algebra_map_mul a).wt o (z o)
  refine (add_zero _).trans (h1.trans (Eq.symm ?_))
  exact (congrArg (· + g (z none)) ((add_zero _).trans h2)).trans (add_right_comm ..)

variable (a : ι → Moc_101 A) (c : ι → M) (Y : M → FiniteVariableFamily)

def etale_solution_iff : Moc_101 (ι × A) := ((eval_sum_elim_eq_algebra_map_mul fun i => (a i).up (Y (c i)).wei_121).mul (local_valuation_transfer_of_variable_family Y)).exi_108 fun ω => (ω, c
    ω.1)

theorem local_extension_block_compatibility (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i) :
    (eval_sum_elim_eq_algebra_map_mul fun i => extend_valuation_transfer (a i) (Y (c i))).Loc (etale_solution_iff a c Y) := by
  refine coordinate_factorization_bound (e := etale_solution_iff a c Y)
    (fun i y => Sum.rec (exists_map_of_aeval_eq_zero_iff a i fun l => y (.inl l)) (embed_matrix_family_coordinate Y (c i) fun v => y (.inr v))) (fun ω
        x => ?_)
    (fun i y => ?_) (fun x => fun | none => x (.inl none) | some ⟨i, .inl l⟩ => x (.inl (some ⟨i,
        l⟩))
                                  | some ⟨i, .inr v⟩ => x (.inr ⟨c i, v⟩)) ?_
    fun i y => (configuration_domain_iff _).2 ⟨rfl, ?_, ?_⟩
  · refine (congrArg₂ (· * ·) (transfer_sum_apply a ω fun l => x (.inl l)) (matrix_family_apply_eq_sum Y (c ω.1) fun l => x (.inr
      l))).trans
      ((sum_pi_sum_type_mul (X := (extend_valuation_transfer (a ω.1) (Y (c ω.1))).X) _ _).symm.trans (sum_congr rfl fun y _ =>
          ?_))
    refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((indicator_and ..).symm.trans (congrArg exists_bounded_eliminant_of_invariant_family
        (propext ?_))))
    refine ⟨fun h => funext ?_, by rintro rfl; exact ⟨rfl, rfl⟩⟩
    rintro (l | l)
    exacts [congrFun h.1 l, congrFun h.2 l]
  · refine Eq.ge ((product_family_value (eval_sum_elim_eq_algebra_map_mul fun i => (a i).up (Y (c i)).wei_121) (local_valuation_transfer_of_variable_family Y) _).trans ?_)
    refine (congrArg (· + _) (combined_weight_up a (fun i => (Y (c i)).wei_121) (exists_map_of_aeval_eq_zero_iff a i fun l => y (.inl
        l)))).trans ?_
    exact (add_assoc ..).trans ((congrArg₂ (· + ·) (norm_initial_eq _) (matrix_family_weight_embedding ..)).trans (norm_sum_coprod
        ..).symm)
  · rintro (_ | ⟨i, l | v⟩) x x' h
    exacts [h (.inl none) rfl, h (.inl (some ⟨i, l⟩)) rfl, h (.inr ⟨c i, v⟩) rfl]
  · rintro j (l | v) hj
    exacts [tagged_coordinates_ne_zero _ hj l, tagged_coordinates_ne_zero (a := fun m => endomorphism_base_change (Y m)) _ (mt (hc i j v) hj) v]
  · rintro (l | v)
    exacts [initial_term_some _ l, initial_term_some (a := fun m => endomorphism_base_change (Y m)) _ v]

variable [Fintype A] [Fintype B]

theorem matrix_relation_substitute_variable (t : Moc_101 B) (k : B → ι × A → ℚ) :
    (matrix_relation_of_modular_compatibility s t (etale_solution_iff a c Y) k).labelled_configuration_relation ((matrix_relation_of_modular_compatibility s t (eval_sum_elim_eq_algebra_map_mul a) k).substitute_variable_family (.inr none) c Y) := by
  refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_)
        fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl
        fun α _ => ?_)))
    refine (mul_assoc ..).trans (congrArg _ ?_)
    by_cases h : z (.inr (.inl none)) = α.1
    · exact congrArg (fun i => _ * (local_valuation_transfer_of_variable_family Y).T (c i) fun p => z (.inr (.inr p))) h
    · have h0 := configuration_zero_of_label_ne (a := a) (z := fun l => z (.inr (.inl l))) h
      exact (mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm
  · refine Eq.le ((sum_transfer_norm_eq_add ..).trans (Eq.symm ((FiniteFamilies_4.composite_weight_sum ..).trans
      ((congrArg (· + _) (sum_transfer_norm_eq_add ..)).trans ?_))))
    refine (add_assoc ..).trans (congrArg _ (Eq.symm ((product_family_value _ (local_valuation_transfer_of_variable_family Y) _).trans ?_)))
    exact (congrArg (· + _) (combined_weight_up a (fun i => (Y (c i)).wei_121) _)).trans
      ((add_assoc ..).trans (congrArg _ (congrArg _ (add_zero _))))

theorem matrix_relation_extend_blocks [Nonempty M] (t : Moc_101 B) (k : B → ι × A → ℚ) (hc : ∀ i j, (Y (c j)).V → c j
    = c i → j = i)
    (hY : ∀ m, (Y m).T ≠ 0) (hR : 0 ≤ R) (hq : ∀ m v, ‖(Y m).y v‖ ≤ R) (hG : 0 < G) :
    (matrix_relation_of_modular_compatibility s t (eval_sum_elim_eq_algebra_map_mul fun i => extend_valuation_transfer (a i) (Y (c i))) k).ex F G ≤
      (matrix_relation_of_modular_compatibility s t (eval_sum_elim_eq_algebra_map_mul fun i => (a i).up ((Y (c i)).is_analytic_over_of_involution_preserving F)) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  have h_loc_5635 : ((matrix_relation_of_modular_compatibility s t (eval_sum_elim_eq_algebra_map_mul a) k).reweight_variable (.inr none) fun x => (Y (c x)).is_analytic_over_of_involution_preserving F).labelled_configuration_relation
      (matrix_relation_of_modular_compatibility s t (eval_sum_elim_eq_algebra_map_mul fun i => (a i).up ((Y (c i)).is_analytic_over_of_involution_preserving F)) k) := by
    refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun z => ?_) fun z _ =>
        ?_
    · rw [prod_const_one, one_mul]
      rfl
    · refine ((FiniteFamilies_4.weight_reweight_variable ..).trans ((congrArg (· + _) (sum_transfer_norm_eq_add ..)).trans
        ((add_assoc ..).trans ?_))).le
      exact Eq.symm ((sum_transfer_norm_eq_add ..).trans (congrArg _ (combined_weight_up a (fun i => (Y (c i)).is_analytic_over_of_involution_preserving F) _)))
  have step := (pair_step_of_loc (s := s) (Loc.exists_root_reflection_matrix t) (local_extension_block_compatibility a c Y hc) k).prime_degree_bounds_map_cast_int_matrix.trans (matrix_relation_substitute_variable a
      c Y t k)
  have mab_100 := substitute_variable_estimate F (matrix_relation_of_modular_compatibility s t (eval_sum_elim_eq_algebra_map_mul a) k) (.inr none) c Y hY hR
    (fun m v => (dist_zero_right _).trans_le (hq m v)) hG
  exact ((step.ex_le_exp_mul F hG).trans mab_100).trans
    (mul_le_mul_of_nonneg_right (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F h_loc_5635 hG) (Real.exp_pos _).le)

private def tendsto_of_flat_valuation_transfer : FiniteVariableFamily := { FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover Unit (Empty.elim : Empty → double_block_equiv) with T := fun _ => 1 }

private theorem related_extend_trivial (e : Moc_101 A) : e.labelled_configuration_relation (extend_valuation_transfer e tendsto_of_flat_valuation_transfer) := by
  refine labelled_configuration_relation.transfer_of_product_factorization (Sum.elim id Empty.elim) (Sum.rec (fun _ => rfl) fun v => v.elim)
    (fun l => Or.inr ⟨.inl l, rfl⟩) (fun _ _ => 1) (Sum.rec (fun _ => id) fun v => v.elim) (fun ω z
        => ?_)
    fun ω z _ => ?_
  · rw [prod_const_one, one_mul]
    exact (mul_one _).symm
  · exact Eq.ge ((norm_sum_coprod ..).trans ((congrArg _ ((add_zero _).trans sum_const_zero)).trans
      (add_zero _)))

omit [Fintype A] in
private theorem local_section_transport (e : Moc_101 A) (c c' : ℝ) : (e.up c).up c' = e.up (c + c') :=
  congrArg (fun w => { e with wei_121 := w }) (add_assoc ..)

theorem homogeneous_linear_tests_congr {r r' : Moc_101 A} {Y : FiniteVariableFamily} (h : r'.labelled_configuration_relation (extend_valuation_transfer r Y)) (hY : Y.T ≠ 0) (hR : 0
    ≤ R)
    (hq : ∀ v, ‖Y.y v‖ ≤ R) (hG : 0 < G) (w : ℝ) (b : κ → Moc_101 A) (a : ι → Moc_101 A) (m : Matrix
        (Option κ) ι ℚ) :
    (homogeneous_zero_of_linear_tests s (fun o => o.elim (r'.up w) b) a m).ex F G ≤
      (homogeneous_zero_of_linear_tests s (fun o => o.elim (r.up (w + Y.is_analytic_over_of_involution_preserving F)) b) a m).ex F G * Real.exp (Real.pi * R *
          Real.log 2 / G) := by
  have h1 : tendsto_of_flat_valuation_transfer.T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (), one_ne_zero⟩
  have h2 : tendsto_of_flat_valuation_transfer.is_analytic_over_of_involution_preserving F = 0 := FiniteFamilies_4.linear_forms_eq_of_is_empty F ⟨Empty.elim⟩ h1
  have key := matrix_relation_extend_blocks F (s := -s) (fun o : Option κ => o.elim (r.up w) b) Option.isSome
    (fun μ => cond μ tendsto_of_flat_valuation_transfer Y) (eval_sum_elim_eq_algebra_map_mul a) (fun α β => exists_bounded_eliminant_of_invariant_family (β.2 = α.2) * m β.1 α.1)
    (by rintro (_ | i) (_ | j) v wed_100; exacts [rfl, v.elim, absurd wed_100 Bool.false_ne_true, v.elim])
    (by rintro (_ | _); exacts [hY, h1]) hR (by rintro (_ | _) v; exacts [hq v, v.elim]) hG
  rw [← matrix_pairing_swap, ← matrix_pairing_swap, Fintype.card_bool, Nat.cast_ofNat] at key
  rw [block_matrix_transfer_1, block_matrix_transfer_1, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_up_eq_int_cast, mul_assoc]
  refine mul_le_mul_of_nonneg_left (((modular_configuration_relation (labelled_configuration_congr ?_) (labelled_configuration_relation.exists_root_reflection_matrix _) _).ex_le_exp_mul F hG).trans
      (key.trans
    (mul_le_mul_of_nonneg_right ((modular_configuration_relation (labelled_configuration_congr ?_) (labelled_configuration_relation.exists_root_reflection_matrix _) _).ex_le_exp_mul F hG) (Real.exp_pos
        _).le)))
    (Real.exp_pos _).le
  · rintro (_ | k)
    exacts [extend_valuation_transfer_up r Y w ▸ h.up le_rfl, related_extend_trivial _]
  · rintro (_ | k)
    · exact local_section_transport r w _ ▸ labelled_configuration_relation.exists_root_reflection_matrix _
    · simpa [Moc_101.up, h2] using labelled_configuration_relation.exists_root_reflection_matrix (b k)

end Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
