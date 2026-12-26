while [ -z "$(tail -1 simple.log 2>/dev/null | grep decided)" ]; do sleep 10; done
