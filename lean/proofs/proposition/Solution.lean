-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke

open D5.S1.Dynamics.PeriodicOrbits

theorem wishpool_solution : wishpool_target_prop := by
  intro n m hn hm w hw d hd
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have update_eq (v : Fin m → ZMod 2) :
      KriepkeCycles.update (n := n) v = BifixCycles.Kriepke.update v := by
    funext x s
    first
    | rfl
    | simp [KriepkeCycles.update, BifixCycles.Kriepke.update, add_ite,
        add_assoc, add_left_comm, add_comm, eq_comm] <;> split_ifs <;> rfl
  have reference_eq : KriepkeCycles.referenceWord m = BifixCycles.Kriepke.reference m := by
    funext r
    simp [KriepkeCycles.referenceWord, BifixCycles.Kriepke.reference] <;> split_ifs <;>
      (first | rfl | omega)
  have natCard_eq {A B : Type} [Fintype A] [Fintype B]
      (h : Fintype.card A = Fintype.card B) : Nat.card A = Nat.card B := by
    simpa only [Nat.card_eq_fintype_card] using h
  have counts := natCard_eq (BifixCycles.Kriepke.result (n := n) w hm hw d hd)
  rw [reference_eq, update_eq w, update_eq (BifixCycles.Kriepke.reference m)]
  simpa only [KriepkeCycles.cycleCount, OrbitCounting.Orbits, OrbitCounting.Stratum] using counts
