import Golemm.Replay
import Golemm.Frontend
import Golemm.Values
import Golemm.Examples
#check Golemm.soundness
#print axioms Golemm.soundness
#print axioms Golemm.SG
#print axioms Golemm.transport
#print axioms Golemm.publication
#print axioms Golemm.Examples.trafficSafe
#print axioms Golemm.Examples.unsafeRejected
#print axioms Golemm.Examples.noUseAfterMove
#print axioms Golemm.Examples.noMoveAfterAlias
#print axioms Golemm.siblings
#print axioms Golemm.Examples.loopSafe
#print axioms Golemm.fieldStore
#print axioms Golemm.noMessageReference

#print axioms Golemm.Replay.certified
#print axioms Golemm.Replay.linkage
#print axioms Golemm.Frontend.boundariesVerified
#print axioms Golemm.Frontend.goCall_recorded
#print axioms Golemm.Frontend.goExtCall_recorded
#print axioms Golemm.Frontend.deferCall_recorded
#print axioms Golemm.Frontend.deferExtCall_recorded
#print axioms Golemm.Frontend.sendMove_consumes_handle
#print axioms Golemm.Frontend.methodCallback_no_private_capture
#print axioms Golemm.Frontend.closureCallback_no_private_capture
#print axioms Golemm.Frontend.goCall_no_private_escape
#print axioms Golemm.Frontend.goExtCall_no_private_escape
#print axioms Golemm.Frontend.callbacks_verified
#print axioms Golemm.Frontend.frontend_sound
#print axioms Golemm.Frontend.translation_valid
#print axioms Golemm.Frontend.func_translation_valid
