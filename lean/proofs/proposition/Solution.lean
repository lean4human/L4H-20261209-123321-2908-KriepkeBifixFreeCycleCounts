-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke

theorem wishpool_solution : wishpool_target_prop := by
  intro n m hn hm w hw d hd
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  simpa only [KriepkeCycles.cycleCount,
    D5.S1.Dynamics.PeriodicOrbits.OrbitCounting.Orbits,
    D5.S1.Dynamics.PeriodicOrbits.OrbitCounting.Stratum,
    KriepkeCycles.update,
    D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke.update,
    KriepkeCycles.referenceWord,
    D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke.reference,
    ← Nat.card_eq_fintype_card] using
    (D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke.result (n := n) w hm hw d hd)
